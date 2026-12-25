const $=id=>document.getElementById(id),g=$('c').getContext('2d',{alpha:false,willReadFrequently:true}),btn=$('export'),fmt=x=>x.toFixed(2).replace('.',','),N=()=>+$('styleMode').value,D=()=>+$('speed').value,T=()=>at(photos.length);
let photos=[],pos=0,ctx,track,source,rec,frame,start,playing=false,loading=false,drag,aborted=false,url;
const cuts=[0,.50,.93,1.4,1.87,2.37,2.80,3.27,3.67,4.17,4.63,5.07,5.53,6,6.4,6.87,7.4,7.87,8.33,8.77,9.23,9.77,10.2,10.67,11.03,11.57,12,12.47,12.87,13.37,13.83,14.37,14.8,15.27];
// Each clip has an independent trim, while the photo rhythm counts only still images.
let timeline=[0],playingClip=null,soundNodes=[],displayIndex=-1;
// Transient analysis at 200 Hz. Estimate a beat period, then follow the actual attacks.
async function detectBeatMap(buffer,progress=()=>{}){
  const sr=buffer.sampleRate,hop=Math.max(1,Math.round(sr/200)),hz=sr/hop;
  const n=Math.floor(buffer.length/hop);
  if(n<hz*1.25)return null;
  const left=buffer.getChannelData(0),right=buffer.numberOfChannels>1?buffer.getChannelData(1):null;
  const bass=new Float32Array(n),mid=new Float32Array(n),high=new Float32Array(n);
  const lowK=1-Math.exp(-2*Math.PI*160/sr),hiK=1-Math.exp(-2*Math.PI*2600/sr);
  let low=0,lp=0,maximum=0;
  for(let i=0;i<n;i++){
    let bl=0,bm=0,bh=0;
    for(let j=i*hop;j<(i+1)*hop;j++){
      let x=right?left[j]*.63+right[j]*.37:left[j];
      low+=lowK*(x-low);lp+=hiK*(x-lp);
      bl+=low*low;bm+=(lp-low)**2;bh+=(x-lp)**2;
    }
    maximum=Math.max(maximum,bl,bm,bh);
    bass[i]=Math.log1p(65*Math.sqrt(bl/hop));mid[i]=Math.log1p(52*Math.sqrt(bm/hop));high[i]=Math.log1p(88*Math.sqrt(bh/hop));
    if(i%4800===4799){progress(Math.round(i/n*52));await new Promise(r=>setTimeout(r,0))}
  }
  if(maximum/hop<1e-8)return null;
  const flux=new Float32Array(n),env=new Float32Array(n);
  for(let i=0;i<n;i++){
    const k=Math.max(0,i-3);
    flux[i]=1.75*Math.max(0,bass[i]-(i?bass[k]:0))+.86*Math.max(0,mid[i]-(i?mid[k]:0))+.86*Math.max(0,high[i]-(i?high[k]:0));
  }
  let avg=0,energy=0,peaks=0;
  const prefix=new Float64Array(n+1);
  for(let i=0;i<n;i++)prefix[i+1]=prefix[i]+flux[i];
  for(let i=0;i<n;i++){
    let a=Math.max(0,i-22),b=Math.min(n,i+23);
    const floor=(prefix[b]-prefix[a])/(b-a);
    const smooth=(prefix[Math.min(n,i+2)]-prefix[Math.max(0,i-1)])/3;
    const e=Math.max(0,smooth-floor*1.17-.018);
    avg=.995*avg+.005*e;
    env[i]=Math.min(4,e/(.6+avg*1.2));energy+=env[i]*env[i];
  }
  for(let i=1;i<n-1;i++)if(env[i]>.11&&env[i]>env[i-1]&&env[i]>=env[i+1])peaks++;
  if(energy<.12||peaks<2)return null;
  progress(55);
  const minLag=Math.floor(hz*60/198),maxLag=Math.ceil(hz*60/58);
  const ac=new Float64Array(4*maxLag+6);
  for(let lag=minLag-3;lag<ac.length&&lag<n;lag++){
    let sum=0;for(let i=lag;i<n;i++)sum+=env[i]*env[i-lag];
    ac[lag]=sum/energy;
    if(lag%110===0){progress(55+Math.floor(22*lag/ac.length));await new Promise(r=>setTimeout(r,0))}
  }
  const near=k=>Math.max(ac[k-1]||0,ac[k]||0,ac[k+1]||0);
  let best=0,lag=0;
  for(let k=minLag;k<=maxLag&&k<n*.49;k++){
    const tempo=60*hz/k,bias=.84+.16*Math.exp(-.5*(Math.log2(tempo/115)/.63)**2);
    const score=bias*(ac[k]+.51*near(2*k)+.26*near(3*k)+.15*near(4*k));
    if(score>best){best=score;lag=k}
  }
  if(!lag||best<.105||ac[lag]<.066)return null;
  if(lag>=2*minLag&&ac[lag]>.34){
    const half=Math.round(lag/2);
    if(near(half)>.89*ac[lag]&&near(half*3)>.74*ac[lag])lag=[half-1,half,half+1].sort((a,b)=>ac[b]-ac[a])[0];
  }
  const denom=2*ac[lag]-ac[lag-1]-ac[lag+1];
  let period=lag+(denom>0 ? .5*(ac[lag+1]-ac[lag-1])/denom:0);
  // Dynamic programming rewards repeated strong attacks while allowing local tempo drift.
  const weight=new Float32Array(n),prev=new Int32Array(n);prev.fill(-1);
  const min=Math.round(period*.79),max=Math.round(period*1.22);
  const meanAmp=Math.max(.01,Math.sqrt(energy/n));
  for(let i=0;i<n;i++){
    let top=0,where=-1;
    for(let j=Math.max(0,i-max);j<=i-min;j++){
      const diff=(i-j-period)/period;
      const candidate=weight[j]-.5*diff*diff*118;
      if(candidate>top){top=candidate;where=j}
    }
    weight[i]=top+Math.min(4,env[i]/meanAmp*.72);
    prev[i]=where;
    if(i%24000===23999){progress(78+Math.floor(20*i/n));await new Promise(r=>setTimeout(r,0))}
  }
  let end=n-1;
  for(let i=Math.max(0,n-Math.ceil(period*1.5));i<n;i++)if(weight[i]>weight[end])end=i;
  let chain=[];for(let j=end;j>=0;j=prev[j])chain.push(j);
  chain.reverse();
  if(chain.length<3)return null;
  const strong=chain.filter(j=>env[j]>meanAmp*.55);
  if(strong.length<3||strong.length<.17*chain.length)return null;
  const gaps=chain.slice(1).map((j,i)=>j-chain[i]).sort((a,b)=>a-b);
  const med=gaps[Math.floor(gaps.length/2)];
  const typical=gaps.filter(d=>Math.abs(d-med)<.09*med);
  if(typical.length)period=typical.reduce((a,b)=>a+b,0)/typical.length;
  let beats=chain.map(i=>Math.max(0,(i-.75)/hz));
  const step=period/hz;
  for(let a=beats[0]-step;a>=-.012;a-=step)beats.unshift(Math.max(0,a));
  for(let a=beats.at(-1)+step;a<buffer.duration-.008;a+=step)beats.push(a);
  return {beats,step,bpm:Math.round(60/step),confidence:Math.min(1,best),manual:false};
}
let beatMap=null,detectedMap=null,taps=[];
const inSync=()=>!!(track&&beatMap&&$('autoBeat').checked);
const beatStep=()=>beatMap?.step||D();
// Keep previous preference values for half, one, two and four beats.
const divisions=[
  ['0.25',1,4,'¼'],['1/3',1,3,'⅓'],['0.5',1,2,'½'],['2/3',2,3,'⅔'],['0.75',3,4,'¾'],
  ['1',1,1,'1'],['1.5',3,2,'1½'],['2',2,1,'2'],['3',3,1,'3'],['4',4,1,'4'],
  ['6',6,1,'6'],['8',8,1,'8'],['12',12,1,'12'],['16',16,1,'16'],['24',24,1,'24'],['32',32,1,'32']
].map(([id,num,den,label])=>({id,num,den,label,beats:num/den}));
const pulse=id=>divisions.find(d=>d.id===id)||divisions[5];
const albumBeat=()=>pulse($('beatEvery').value);
const factor=()=>albumBeat().beats;
for(const d of divisions){
  if(d.beats<=8)$('beatEvery').add(new Option('Tiap '+d.label+' ketukan',d.id,d.id==='1',d.id==='1'));
  $('itemBeats').add(new Option(d.label+' ketukan',d.id));
}
const adjusted=p=>p.durationMode==='seconds'||(p.durationMode==='beats'&&inSync());
const followsBeat=p=>inSync()&&(p.durationMode==='beats'||(!adjusted(p)&&(!p.v||$('videoBeat').checked)));
const timedVideo=p=>p.v&&(adjusted(p)||followsBeat(p));
const beatFor=p=>p.durationMode==='beats'?pulse(p.customBeats):albumBeat();
const sourceLength=p=>p.playLen??p.len;
const maxSeconds=p=>Math.max(600,Math.ceil(p.duration||0));
const shortNumber=x=>String(+x.toFixed(2)).replace('.',',');
const timeShift=()=>+$('beatNudge').value/1000;
const clipRate=p=>p.rate||1;
function lowerBound(arr,x){
  let l=0,h=arr.length;
  while(l<h){const m=(l+h)>>1;if(arr[m]<x)l=m+1;else h=m}
  return l;
}
// Music repeats from the chosen source offset, so the beat phase also restarts there.
function makeGrid(end){
  const span=track.duration-+$('offset').value,step=beatStep(),off=+$('offset').value;
  const marks=[],section=[];
  for(const t of beatMap.beats){
    const adjusted=t+timeShift()-off;
    if(adjusted>=-.001&&adjusted<span-.001)section.push(Math.max(0,adjusted));
  }
  if(span>step*.55&&section.length){
    for(let start=0;start<=end;start+=span){
      for(const t of section){
        const x=start+t;
        if(x>end+step)break;
        if(!marks.length||x-marks.at(-1)>.42*step)marks.push(x);
      }
      if(!on('loop'))break;
    }
  }
  for(let t=(marks.at(-1)??0)+step;t<=end+step*3;t+=step)marks.push(t);
  const halves=[];
  if(marks[0]>.70*step)halves.push(marks[0]-.5*step);
  marks.forEach((t,i)=>{if(i)halves.push((marks[i-1]+t)/2);halves.push(t)});
  return {marks,halves,parts:new Map([[1,marks],[2,halves]])};
}
function nearestMark(arr,target){
  const k=lowerBound(arr,target);
  if(k===0)return arr[0];
  if(k>=arr.length)return arr.at(-1);
  return arr[k]-target<target-arr[k-1]?arr[k]:arr[k-1];
}
// Interpolate real beat intervals, never a fixed BPM step. Each new edit
// anchors to the song, so rounding at 30 fps cannot accumulate across the album.
function nextCut(grid,start,d){
  const step=beatStep(),div=d.den;
  if(!grid.parts.has(div)){
    const arr=[];
    grid.marks.forEach((end,i)=>{
      const begin=i?grid.marks[i-1]:end-step;
      for(let k=1;k<=div;k++){
        const t=k===div?end:begin+(end-begin)*k/div;
        if(t>=0)arr.push(t);
      }
    });
    grid.parts.set(div,arr);
  }
  const points=grid.parts.get(div);
  const k=lowerBound(points,start+Math.max(.5/30,step/div*.46));
  const end=points[k+d.num-1]??start+step*d.beats;
  return Math.max(start+1/30,Math.round(end*30)/30);
}
function rebuildTime(){
  timeline=[0];let j=0;
  const sync=inSync(),period=beatStep();
  let grid;
  if(sync){
    const end=photos.reduce((t,p)=>t+(p.durationMode==='seconds'?p.customSeconds:
      followsBeat(p)?period*beatFor(p).beats*1.8:p.len+period),period*6);
    grid=makeGrid(end);
  }
  for(const p of photos){
    const start=timeline.at(-1);let finish;
    if(p.durationMode==='seconds'){
      finish=start+p.customSeconds;
    }else if(followsBeat(p)){
      finish=nextCut(grid,start,beatFor(p));
    }else if(p.v){
      finish=start+p.len;
      if(sync){
        let closest=nearestMark(grid.marks,finish);
        if(Math.abs(closest-finish)>p.len*.18)closest=nearestMark(grid.halves,finish);
        if(closest>start+.06&&Math.abs(closest-finish)<=p.len*.18){
          const snapped=Math.round(closest*30)/30;
          finish=Math.abs(snapped-finish)<=p.len*.18?snapped:closest;
        }
      }
    }else finish=start+photoAt(j+1)-photoAt(j);
    p.slot=finish-start;
    if(p.v){
      const prev=sourceLength(p),timed=timedVideo(p);
      // Explicit durations play from the chosen in-point at real speed.
      // Once the footage ends only the last frame and backing music remain.
      p.playLen=timed?Math.min(p.slot,p.duration-p.from):p.len;
      p.rate=!timed&&sync?p.len/p.slot:1;
      if(Math.abs(prev-p.playLen)>.0001)updatePosters(p);
    }else j++;
    timeline.push(finish);
  }
  syncLabels();
}
function syncLabels(){
  const synced=inSync();
  $('speed').disabled=$('rhythm').disabled=synced;
  $('autoBeat').disabled=!beatMap;$('beatOptions').hidden=!synced;
  $('interval').textContent=synced?'≈ '+fmt(beatStep()*factor())+' detik':fmt(D())+' detik';
  $('syncedLayout').hidden=!synced;$('defaultRhythm').hidden=synced;
  $('beatBadge').hidden=false;
  $('beatReadout').hidden=!synced||!photos.length;
  $('beatReadout').textContent=synced?beatMap.bpm+' BPM · '+albumBeat().label+' ketukan':'';
  $('beatBadge').textContent=beatMap?(beatMap.manual?'Tempo manual':'Beat terdeteksi')+' · '+beatMap.bpm+' BPM':'Beat belum terdeteksi';
  $('timingLabel').textContent=synced?'Jeda sesuai musik':'Jeda antarfoto';
  $('syncSummary').textContent=synced?'Ikuti musik · '+beatMap.bpm+' BPM · '+$('beatEvery').selectedOptions[0].textContent:'';
  $('timingLink').hidden=!synced;
  $('tapReset').hidden=!(detectedMap&&beatMap?.manual);
  $('nudgeText').textContent=(timeShift()>0?'+':'')+$('beatNudge').value+' ms';
  if(synced){
    const d=albumBeat();
    $('beatEstimate').textContent='≈ '+fmt(d.beats*beatStep())+' dtk/foto';
    $('beatHelp').textContent=(d.num===1&&d.den>1?d.den+' foto per ketukan. ':
      d.den>1?d.den+' foto setiap '+d.num+' ketukan. ':'')+'Ketuk satu foto atau video untuk mengatur durasinya sendiri.';
    $('videoBeatHint').textContent=on('videoBeat')?'Klip diputar dari titik mulai. Frame terakhir ditahan jika klip lebih pendek.':
      'Video mengikuti potongannya. Durasi khusus tiap media tetap berlaku.';
  }
  $('syncAdvice').textContent=!beatMap?'Ketukan belum terbaca jelas. Ketuk tempo 4 kali saat musik diputar atau gunakan jeda manual.':
    !synced?'Jeda foto diatur lewat Tata letak. Durasi klip mengikuti potongan yang kamu pilih.':
    'Geser waktu pergantian jika ketukannya terasa kurang pas.';
  if(synced&&photos.length)$('syncAdvice').textContent+=' Durasi album '+fmt(T())+' dtk.';
}
function selectMusicPanel(){
  document.querySelector('[data-panel=audio]').click();
  $('beatPanel').scrollIntoView({block:'nearest'});
}
$('timingLink').onclick=selectMusicPanel;
$('goMusic').onclick=selectMusicPanel;
function changeTiming(reset=false){
  if(loading)return;
  const i=active(),fraction=photos.length?clamp((pos-at(i))/(at(i+1)-at(i))):0;
  stop();invalidate();rebuildTime();last=-1;
  $('seek').max=T()||1;
  pos=photos.length&&!reset?at(i)+fraction*(at(i+1)-at(i)):0;
  if(track)waveform();
  updateTimeBadges();draw();
}
$('autoBeat').onchange=()=>changeTiming(true);
$('beatEvery').onchange=()=>changeTiming(true);
$('videoBeat').onchange=()=>changeTiming(true);
$('beatNudge').oninput=()=>changeTiming(false);
$('nudgeZero').onclick=()=>{$('beatNudge').value=0;changeTiming()};
$('tapReset').onclick=()=>{beatMap=detectedMap;$('autoBeat').checked=true;$('beatNudge').value=0;$('tempo').textContent='Ketukan otomatis dipakai kembali.';changeTiming(true)};
$('pick').onclick=()=>$('music').click();
$('music').onchange=async e=>{
  const f=e.target.files[0];if(!f)return;
  stop();lock(true);$('status').textContent='Membaca berkas suara…';
  try{
    ctx??=new AudioContext();
    const next=await ctx.decodeAudioData(await f.arrayBuffer());
    if(next.duration<.05)throw Error('Audio terlalu pendek');
    const progress=v=>{$('pick').textContent='Mencari beat '+v+'%';$('status').textContent='Menganalisis ketukan musik di perangkatmu…'};
    progress(0);await new Promise(r=>setTimeout(r,12));
    let result=null;
    try{result=await detectBeatMap(next,progress)}catch(err){console.info('beat detection',err.message)}
    lastMusicFile=f;track=next;detectedMap=beatMap=result;taps=[];
    $('beatNudge').value=0;$('autoBeat').checked=!!result;
    $('audioName').textContent=f.name;$('offset').max=Math.max(0,track.duration-.2);$('offset').value=0;$('offsetLabel').textContent='0 dtk';
    $('sound').hidden=$('removeAudio').hidden=false;
    $('tempo').textContent='Jika tempo kurang pas, ketuk 4 kali mengikuti lagu.';
    $('musicNote').hidden=true;
    refresh();waveform();
    $('status').textContent=result?'Sinkronisasi aktif. Putar untuk mengecek pergantian gambar.':'Audio siap. Ketuk tempo jika musik tidak memiliki beat yang jelas.';
  }catch{$('status').textContent='Suara tidak terbaca. Pilih MP3, WAV, atau video dengan audio yang didukung browser.'}
  finally{lock(false);e.target.value='';$('pick').textContent='♫ Pilih lagu / video'}
};
$('offset').oninput=()=>{$('offsetLabel').textContent=fmt(+$('offset').value)+' dtk';changeTiming(true)};
$('removeAudio').onclick=()=>{
  stop();lastMusicFile=null;track=beatMap=detectedMap=null;taps=[];$('sound').hidden=$('removeAudio').hidden=true;
  $('musicNote').hidden=false;$('audioName').textContent='Tanpa musik';$('autoBeat').checked=false;
  refresh();$('status').textContent='Musik dihapus. Jeda antarfoto mengikuti Tata letak.';
};
$('tap').onclick=()=>{
  let t=performance.now();
  if(t-taps.at(-1)>1800)taps=[];
  taps.push(t);
  if(taps.length<4){$('tempo').textContent='Ketukan '+taps.length+' dari 4';return}
  const times=taps.slice(1).map((x,i)=>x-taps[i]).sort((a,b)=>a-b);
  const step=times[1]/1000;taps=[];
  if(step<.16||step>1.7){$('tempo').textContent='Coba ketuk lagi dengan jeda teratur.';return}
  const off=+$('offset').value,span=track.duration-off,here=off+(on('loop')?pos%span:pos);
  const phase=((here%step)+step)%step;
  let beats=[];for(let i=phase;i<track.duration;i+=step)beats.push(i);
  beatMap={manual:true,step,beats,bpm:Math.round(60/step)};
  $('beatNudge').value=0;$('autoBeat').checked=true;
  $('tempo').textContent='Tempo manual diterapkan. Putar ulang untuk mengecek.';changeTiming(true);
};

function at(i){return timeline[i]??timeline[timeline.length-1]}
const hasSound=()=>!!track||photos.some(p=>p.useSound&&p.sound);
const clipTime=(p,elapsed)=>p.from+Math.max(0,Math.min(sourceLength(p)-.001,elapsed*clipRate(p)));
function videoEvent(v,event,trigger,limit=12000){
  return new Promise((resolve,reject)=>{
    let timer;
    const done=(err)=>{
      clearTimeout(timer);v.removeEventListener(event,ready);v.removeEventListener('error',fail);
      if(err)reject(err);else resolve();
    };
    const ready=()=>done(),fail=()=>done(Error('Klip tidak bisa dibaca'));
    v.addEventListener(event,ready);v.addEventListener('error',fail);
    timer=setTimeout(fail,limit);
    try{trigger()}catch(e){done(e)}
  });
}
async function frameAt(v,time){
  if(v.error)throw Error('Format video tidak didukung');
  const target=Math.min(v.duration-.0001,Math.max(0,time));
  if(!v.seeking&&v.readyState>=2&&Math.abs(v.currentTime-target)<.0001)return;
  await videoEvent(v,'seeked',()=>{v.currentTime=target});
  if(v.readyState<2)await videoEvent(v,'loadeddata',()=>{});
}
function grab(v,max=1280){
  const c=document.createElement('canvas'),k=Math.min(1,max/Math.max(v.videoWidth,v.videoHeight));
  c.width=Math.max(1,Math.round(k*v.videoWidth));c.height=Math.max(1,Math.round(k*v.videoHeight));
  c.getContext('2d').drawImage(v,0,0,c.width,c.height);return c;
}
function detach(v){v.pause();v.removeAttribute('src');v.load()}
function dispose(p){
  if(!p?.v){releaseStill(p);return}
  p.removed=true;clearTimeout(p.postTimer);p.v.onseeked=null;
  if(playingClip===p)playingClip=null;
  detach(p.v);URL.revokeObjectURL(p.src);p.sound=null;
}
async function videoElement(src){
  const v=document.createElement('video');
  v.muted=true;v.defaultMuted=true;v.playsInline=true;v.preload='auto';
  try{
    await videoEvent(v,'loadeddata',()=>{v.src=src;v.load()});
    if(!v.videoWidth||!v.videoHeight)throw Error('Berkas tidak memiliki gambar video');
    if(!Number.isFinite(v.duration))await videoEvent(v,'seeked',()=>{v.currentTime=1e8});
    if(!(v.duration>0&&Number.isFinite(v.duration)))throw Error('Durasi tidak tersedia');
    v.width=v.videoWidth;v.height=v.videoHeight;
    return v;
  }catch(e){detach(v);throw e}
}
async function videoItem(file,saved=null){
  const src=URL.createObjectURL(file);let v;
  try{
    v=await videoElement(src);
    const duration=v.duration;
    const from=Number.isFinite(saved?.from)?Math.min(Math.max(0,duration-.01),Math.max(0,saved.from)):0;
    const len=Number.isFinite(saved?.len)?Math.min(duration-from,Math.max(.01,saved.len)):Math.min(3,duration);
    await frameAt(v,Math.max(from,from+len-.018));let still=grab(v,1920);
    await frameAt(v,from);
    let item={v,src,file,name:file.name,im:grab(v),still,duration,from,len,useSound:false,sound:null,thumb:grab(v,172).toDataURL('image/jpeg',.84)};
    v.onseeked=()=>{
      if(!offline&&!playing&&!trial&&!item.removed&&photos[active()]===item){
        redrawPaused();
      }
    };
    return item;
  }catch(e){if(v)detach(v);URL.revokeObjectURL(src);throw e}
}
function redrawPaused(){
  if(!photos.length||shots.length!==photos.length)return;
  const i=active();render(i,clamp((pos-at(i))/(at(i+1)-at(i))),pos);
  if(edited){mirror();paintCropPreview()}
}
function pauseClip(){
  if(playingClip){playingClip.v.pause();playingClip=null}
}
function syncVideo(i){
  if(offline)return;
  const p=photos[i];
  if(playingClip&&playingClip!==p)pauseClip();
  if(!p?.v)return;
  const v=p.v,desired=clipTime(p,pos-at(i));
  if(Math.abs(v.playbackRate-clipRate(p))>.0001)v.playbackRate=clipRate(p);
  if((playing||trial)&&pos<T()-.0001&&pos-at(i)<sourceLength(p)/clipRate(p)-.0001){
    if(playingClip!==p){
      playingClip=p;
      if(Math.abs(v.currentTime-desired)>.012)v.currentTime=desired;
      v.play().catch(()=>{if(playingClip===p)playingClip=null});
    }else if(!v.seeking&&Math.abs(v.currentTime-desired)>.15)v.currentTime=desired;
  }else{
    pauseClip();
    if(Math.abs(v.currentTime-desired)>.0001)v.currentTime=desired;
  }
}
// The last in-range frame remains in the stack. Decode it apart from the preview player.
function updatePosters(p){
  clearTimeout(p.postTimer);
  const version=p.revision=(p.revision||0)+1;
  p.postTimer=setTimeout(()=>refreshPosters(p,version),180);
}
async function refreshPosters(p,version){
  if(p.removed||p.revision!==version)return;
  clearTimeout(p.postTimer);
  const work=(async()=>{
    let v;
    try{
      v=await videoElement(p.src);await frameAt(v,p.from);let im=grab(v),thumb=grab(v,172).toDataURL('image/jpeg',.84);
      await frameAt(v,Math.max(p.from,p.from+sourceLength(p)-.018));let still=grab(v,1920);
      if(p.removed||p.revision!==version)return;
      Object.assign(p,{im,thumb,still,bg:null,doneRevision:version});
      last=-1;const b=$('list').children[photos.indexOf(p)];if(b)b.firstChild.src=thumb;
      if(edited===p)paintCropPreview();
      if(!playing&&!trial&&!offline)redrawPaused();
    }catch{if(!p.removed&&p.revision===version)p.still=p.im}
    finally{if(v)detach(v)}
  })();
  p.waitForPoster=work;p.updating=version;await work;
}
async function flushPosters(){
  for(const p of photos){
    if(aborted)break;
    if(p.v&&p.revision&&p.doneRevision!==p.revision)
      await (p.updating===p.revision?p.waitForPoster:refreshPosters(p,p.revision));
  }
}
function infoTime(p){return fmt(p.len)+' dtk'}
function showDuration(p){
  const mode=p.durationMode||'auto',sync=inSync(),sec=mode==='seconds',beats=mode==='beats';
  $('durationAuto').setAttribute('aria-pressed',String(mode==='auto'));
  $('durationSec').setAttribute('aria-pressed',String(sec));
  $('durationBeat').setAttribute('aria-pressed',String(beats));
  $('durationBeat').disabled=!sync;
  $('durationReadout').textContent=fmt(p.slot)+' dtk';
  $('secondsBox').hidden=!sec;
  $('itemBeats').hidden=!sync||!beats;
  if(sec){
    if(document.activeElement!==$('itemSeconds'))$('itemSeconds').value=shortNumber(p.customSeconds);
    $('shorter').disabled=p.customSeconds<=.1;
    $('longer').disabled=p.customSeconds>=maxSeconds(p);
    for(const b of $('quickTimes').children)b.setAttribute('aria-pressed',String(+b.value===p.customSeconds));
  }
  if(sync&&beats){
    $('itemBeats').value=p.customBeats;
    for(let i=0;i<divisions.length;i++){
      const d=divisions[i];
      $('itemBeats').options[i].textContent=d.label+' ketukan  ·  ≈ '+fmt(d.beats*beatStep())+' dtk';
    }
  }
  let tip;
  if(sec)tip=sync?'Durasi ini tetap. Pergantian berikutnya kembali mengikuti musik.':'Durasi ini hanya untuk '+(p.v?'video':'foto')+' yang kamu pilih.';
  else if(beats)tip=sync?'Lama tampil mengikuti tempo lagu.':'Pilihan '+pulse(p.customBeats).label+' ketukan dijeda sampai Ikuti beat musik aktif lagi.';
  else if(followsBeat(p))tip='Mengikuti jeda album setiap '+albumBeat().label+' ketukan.';
  else tip=p.v?'Mengikuti potongan video.':'Mengikuti jeda album.';
  if(!sync&&!beats&&!sec)tip+=' Aktifkan beat di tab Musik untuk memakai ketukan.';
  $('durationHint').textContent=tip;
  const extra=p.v?p.slot-sourceLength(p):0;
  $('freezeHint').hidden=!timedVideo(p)||extra<.001;
  $('freezeHint').textContent=extra>0?'Video habis lebih dulu. Gambar terakhir ditahan '+fmt(extra)+' dtk.':'';
}
function setDuration(mode,value){
  if(!edited||mode==='beats'&&!inSync())return;
  const p=edited;
  trialStop();
  if(mode==='seconds'){
    const seconds=value??p.customSeconds??p.slot;
    if(!Number.isFinite(seconds))return;
    p.customSeconds=Math.min(maxSeconds(p),Math.max(.1,Math.round(seconds*100)/100));
  }else if(mode==='beats'){
    p.customBeats=pulse(value??p.customBeats??(p.v&&!followsBeat(p)?
      divisions.reduce((a,b)=>Math.abs(a.beats*beatStep()-p.slot)<=Math.abs(b.beats*beatStep()-p.slot)?a:b).id:albumBeat().id)).id;
  }
  p.durationMode=mode;
  invalidate();rebuildTime();last=-1;
  const i=photos.indexOf(p);
  pos=at(i)+p.slot*(p.v ? .08 : .61);
  $('seek').max=T();updateTimeBadges();syncEditor();draw();
}
$('durationAuto').onclick=()=>setDuration('auto');
$('durationSec').onclick=()=>setDuration('seconds');
$('durationBeat').onclick=()=>setDuration('beats');
$('itemBeats').onchange=e=>setDuration('beats',e.target.value);
$('shorter').onclick=()=>setDuration('seconds',edited.customSeconds-.5);
$('longer').onclick=()=>setDuration('seconds',edited.customSeconds+.5);
for(const b of $('quickTimes').children)b.onclick=()=>setDuration('seconds',+b.value);
$('itemSeconds').oninput=e=>{
  if(!edited)return;
  const raw=e.target.value.trim().replace(',','.');
  if(/^(?:\d+|\d*\.\d{1,2})$/.test(raw)&&+raw>=.1&&+raw<=maxSeconds(edited))setDuration('seconds',+raw);
  else $('durationHint').textContent='Masukkan 0,1 sampai '+maxSeconds(edited)+' detik, maksimal dua angka desimal.';
};
$('itemSeconds').onblur=e=>{
  if(!edited||edited.durationMode!=='seconds')return;
  e.target.value=shortNumber(edited.customSeconds);showDuration(edited);
};
$('itemSeconds').onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();e.target.blur()}};
function displayClip(p){
  showDuration(p);
  $('cutBox').hidden=!p.v;
  $('focusBox').classList.toggle('hasClip',!!p.v);
  $('oneFit').options[1].textContent=p.v?'Video utuh · tanpa potong':'Foto utuh · tanpa potong';
  $('itemFit').textContent=p.v?'Bingkai video ini':'Bingkai foto ini';
  $('center').textContent=p.v?'Reset klip':'Reset foto';
  $('replay').textContent=p.v?'▷ Putar klip':'▷ Coba gerakan';
  if(!p.v)return;
  $('normalCut').hidden=!!timedVideo(p);
  const min=Math.min(.1,p.duration);
  $('clipStart').max=Math.max(0,p.duration-min);$('clipStart').value=p.from;
  $('clipLength').min=min;$('clipLength').max=p.duration-p.from;$('clipLength').value=p.len;
  $('startNumber').textContent=fmt(p.from)+' dtk';$('lengthNumber').textContent=infoTime(p);
  $('cutSummary').textContent=fmt(p.from)+' – '+fmt(p.from+sourceLength(p))+' dari '+fmt(p.duration)+' dtk';
  $('clipSound').checked=!!p.useSound;$('clipSound').disabled=!!p.decoding;
  $('clipNote').textContent=p.decoding?'Membaca suara…':p.soundError?'Suara tidak terbaca. Klip tetap bisa dipakai tanpa suara.':p.useSound?'Suara asli ikut dalam video.':'Suara klip dimatikan.';
  $('fullClip').disabled=p.from===0&&Math.abs(sourceLength(p)-p.duration)<.001&&Math.abs(p.slot-p.duration)<.001;
}
function trimClip(from,len,end=false){
  const p=edited;if(!p?.v)return;
  trialStop();invalidate();p.from=Math.max(0,Math.min(p.duration-Math.min(.1,p.duration),from));
  p.len=Math.min(p.duration-p.from,Math.max(Math.min(.1,p.duration),len));rebuildTime();
  const i=photos.indexOf(p);
  pos=at(i)+(end?Math.max(.001,p.slot-.035):0);
  $('seek').max=T();updatePosters(p);updateEffects();syncEditor();draw();
}
$('clipStart').oninput=e=>trimClip(+e.target.value,edited.len);
$('clipLength').oninput=e=>trimClip(edited.from,+e.target.value,true);
$('fullClip').onclick=()=>{
  const p=edited;
  p.durationMode='seconds';p.customSeconds=p.duration;
  trimClip(0,p.duration);
};
$('clipSound').onchange=async e=>{
  const p=edited;if(!p?.v)return;
  trialStop();invalidate();p.useSound=e.target.checked;p.soundError=false;
  if(p.useSound&&!p.sound){
    p.decoding=true;displayClip(p);
    try{
      ctx??=new AudioContext();p.sound=await ctx.decodeAudioData(await p.file.arrayBuffer());
    }catch{p.useSound=false;p.soundError=true}
    finally{p.decoding=false}
  }
  if(edited===p)displayClip(p);
  if(!p.removed){lock(loading);updateEffects();draw();markDirty()}
};
function stopAudio(){
  for(const node of soundNodes){try{node.stop()}catch{}node.disconnect()}
  soundNodes=[];
}
// The preview and exported audio both use the same trims, music offset, volume and loop.
function scheduleAudio(ac,output,from=0,until=T(),solo=null){
  const now=ac.currentTime,nodes=[];
  function playPart(buffer,delay,offset,len,gain,loop=false,music=false,rate=1){
    if(!buffer||offset>=buffer.duration||len<=0)return;
    if(!loop)len=Math.min(len,(buffer.duration-offset)/rate);
    const source=ac.createBufferSource(),amp=ac.createGain(),when=now+delay;
    source.buffer=buffer;source.loop=loop;source.playbackRate.value=rate;
    if(loop){source.loopStart=+$('offset').value;source.loopEnd=buffer.duration}
    source.connect(amp);amp.connect(output);
    amp.gain.setValueAtTime(gain,when);
    amp.gain.setValueAtTime(gain,when+Math.max(0,len-(music ? .55 : .018)));
    amp.gain.linearRampToValueAtTime(0,when+len);
    source.start(when,offset);source.stop(when+len);nodes.push(source);
  }
  if(!solo&&track){
    const begin=+$('offset').value,repeat=on('loop'),span=track.duration-begin;
    playPart(track,0,begin+(repeat?from%span:from),until-from,+$('volume').value/100,repeat,true);
  }
  photos.forEach((p,i)=>{
    if(!p.useSound||!p.sound||(solo&&solo!==p))return;
    const first=Math.max(from,at(i)),end=Math.min(until,at(i+1),at(i)+sourceLength(p)/clipRate(p));
    if(end>first)playPart(p.sound,first-from,p.from+(first-at(i))*clipRate(p),end-first,1,false,false,clipRate(p));
  });
  return nodes;
}
let audioOrigin=null;
function startAudio(dest,from=pos,until=T(),solo=null){
  stopAudio();audioOrigin=null;if(!hasSound())return;
  ctx??=new AudioContext();ctx.resume();
  audioOrigin=ctx.currentTime-from;soundNodes=scheduleAudio(ctx,dest||ctx.destination,from,until,solo);
}
$('volume').oninput=()=>{stop();invalidate();$('volText').textContent=$('volume').value+'%'};

function photoAt(i){return N()>=9&&$('rhythm').checked?(Math.floor(i/34)*15.73+cuts[i%34])*D()/.46:i*D()}
function active(){return Math.max(0,Math.min(photos.length-1,lowerBound(timeline,pos+.000001)-1))}
const pattern=[[4,76],[0,79],[3,71],[1,76],[2,70],[4,73],[4,91],[0,72],[3,68],[0,68],[2,70],[1,78],[4,74],[3,70],[2,66],[0,71],[1,69],[2,61],[3,69],[0,63],[2,66],[1,69],[3,69],[4,69],[2,71],[1,66],[0,71],[3,78],[0,74],[1,68],[2,71],[1,69],[0,66],[3,67]];
const layouts=[
[[.25,0,.75,.75],[0,.30,.70,.70]],
[[0,.5,1,.5],[.17,.20,.66,.6,-3,1]],
[[0,0,.69,.67],[.32,.38,.68,.62],[.07,.58,.43,.31,4,1]],
[],
[[.5,0,.5,1],[0,.22,1,.56]],
[[.10,.115,.8,.76,3,1],[.02,.54,.59,.4,-5,1]],
[[0,0,1,.34],[0,.66,1,.34]],
[[0,.21,.73,.79],[.31,0,.69,.62],[.15,.27,.70,.53,2,1]],
[[.08,.32,.84,.38,-2,1]],
[[0,0,.5,.5],[.5,.5,.5,.5],[.5,0,.5,.5]]];
const full=[0,0,1,1],on=id=>$(id).checked,clamp=t=>Math.min(1,Math.max(0,t)),ease=t=>1-(1-clamp(t))**3;
// Generate one set of effects per album. Rendering, scrubbing and export only read it.
const entranceNames={cut:'Langsung',left:'Dari kiri',right:'Dari kanan',up:'Dari bawah',down:'Dari atas',fade:'Memudar',tilt:'Ayun ringan',pop:'Pop halus'};
const zoomNames={off:'Tanpa zoom',in:'Mendekat',out:'Menjauh'};
for(const [key,name] of Object.entries(entranceNames)){
  $('moves').append(new Option(name,key));
  $('oneArrival').add(new Option(name,key));
}
const mixMode=()=>$('arrival').value.startsWith('mix');
let last=-1,cache=document.createElement('canvas'),highlight,shots=[],edited=null,trial=0;
const pick=a=>a[Math.floor(Math.random()*a.length)];
function chooseSome(n,d,avoid=new Set()){
  let result=new Set();
  if(!d||!n||n===1&&d>1)return result;
  const count=Math.max(1,Math.round(n/d));
  for(let k=0;k<count;k++){
    let slot=[];
    for(let j=Math.floor(k*n/count);j<Math.floor((k+1)*n/count);j++)slot.push(j);
    let pool=slot.filter(i=>!avoid.has(i)&&!result.has(i-1));
    if(!pool.length)pool=slot.filter(i=>!avoid.has(i));
    result.add(pick(pool.length?pool:slot));
  }
  return result;
}
function assignEffects(which='both'){
  const n=photos.length;
  const previousSet=attr=>new Set(photos.flatMap((p,i)=>p[attr]&&p[attr]!=='off'&&p[attr]!=='cut'?[i]:[]));
  const zooms=which==='arrival'?previousSet('autoMove'):chooseSome(n,+$('motion').value,which==='motion'?previousSet('autoEnter'):new Set());
  const moves=chooseSome(n,mixMode()?+$('arrival').value.slice(3):0,zooms);
  let previous='',zoom=Math.random()>.5?'in':'out';
  photos.forEach((p,i)=>{
    if(which!=='arrival')p.autoMove=zooms.has(i)?zoom:'off';
    if(zooms.has(i))zoom=zoom==='in'?'out':'in';
    if(which==='motion')return;
    let types=['left','right','up','down','fade','tilt'].filter(x=>x!==previous&&x!==p.autoEnter);
    p.autoEnter=moves.has(i)?(previous=pick(types)):'cut';
  });
}
const standardMove=p=>+$('motion').value===0?'off':p.autoMove||'off';
const standardEnter=p=>mixMode()?p.autoEnter||'cut':$('arrival').value;
const orDefault=(v,d)=>v&&v!=='default'?v:d;
function defaultWhole(p,W,H){
  let fit=$('fit').value,rel=(p.im.width/p.im.height)/(W/H);
  return fit==='whole'||fit==='auto'&&Math.min(rel,1/rel)<.72;
}
function prepare(){
  rebuildTime();
  last=-1;shots=[];
  let n=N(),block=[],start=0,m=0;
  for(let i=0;i<photos.length;i++){
    const p=photos[i],im=p.im;
    let X=360,Y=640,W=720,H=1280,angle=0,card=false,base=true,anchor=4;
    if(n>=9){
      m=Math.floor(i/5);
      let [a,size]=pattern[i%pattern.length];
      if(Math.floor(i/pattern.length)%2&&a<4)a^=1;
      anchor=p.place>=0?p.place:a;
      base=i===0||anchor===5;
      if(!base){
        let s=Math.min(1,size*$('stackScale').value/10000);W*=s;H*=s;
        if(n===11){W=Math.min(720,W*1.29);H=Math.min(H,W*im.height/im.width,720)}
        if(n===10){W*=.88;H*=.84;card=on('paper');angle=on('rotate')?[-.066,.042,-.029,.08][i%4]:0}
      }
    }else{
      if(!i||i>start+block.length){
        if(i)m++;
        start=i;block=n?layouts[2].slice(0,n-1):layouts[m%layouts.length];
      }
      const k=i-start,flip=Math.floor(m/10)%2===1;
      let [x,y,w,h,a=0,f]=k?block[k-1]:full;
      if(flip)x=1-x-w;
      X=(x+w/2)*720;Y=(y+h/2)*1280;W=w*720;H=h*1280;
      base=!k;card=f&&on('paper');angle=(on('rotate')?a:0)*(flip?-1:1)*Math.PI/180;
    }
    let inherited=defaultWhole(p,W,H);
    let whole=p.fit==='native'||orDefault(p.fit,inherited?'whole':'fill')==='whole';
    if(whole){
      const ratio=Math.min(W/im.width,H/im.height);
      W=im.width*ratio;H=im.height*ratio;
    }
    if(n>=9&&!base){
      X=anchor>=4?360:anchor%2?720-W/2:W/2;
      Y=anchor>=4?640:anchor<2?H/2:1280-H/2;
      if(n===10){X=360+(X-360)*.74;Y=640+(Y-640)*.8}
    }
    let pad=!base?(card?10:+$('edge').value?4:0):0;
    let move=orDefault(p.move,standardMove(p)),enter=orDefault(p.enter,standardEnter(p));
  // For automatic slides, start on a side with enough space for the whole photo.
  if(whole&&mixMode()&&(!p.enter||p.enter==='default')){
    if((enter==='left'||enter==='right')&&W>680)enter=H>1240?'fade':(Y<=640?'up':'down');
    if((enter==='up'||enter==='down')&&H>1240)enter=W>680?'fade':(X<=360?'right':'left');
    if(enter==='left'&&X-W/2<10)enter='right';
    if(enter==='right'&&720-X-W/2<10)enter='left';
    if(enter==='up'&&1280-Y-H/2<10)enter='down';
    if(enter==='down'&&Y-H/2<10)enter='up';
  }
    shots.push({i,p,X,Y,W,H,angle,card,pad,whole,inherited,base,move,enter,m,start});
  }
}
function cover(b,im,w,h){
  const ratio=Math.max(w/im.width,h/im.height),cw=w/ratio,ch=h/ratio;
  b.drawImage(im,(im.width-cw)/2,(im.height-ch)/2,cw,ch,0,0,w,h);
}
function blurredPhoto(p){
  if(!p.bg){
    let c=document.createElement('canvas');c.width=144;c.height=256;
    const bg=c.getContext('2d');bg.fillStyle='#1c2926';bg.fillRect(0,0,144,256);
    bg.save();bg.filter='blur(8px)';bg.translate(-16,-28);cover(bg,p.im,176,312);bg.restore();
    bg.fillStyle='#0c141f59';bg.fillRect(0,0,144,256);p.bg=c;
  }
  return p.bg;
}
function backdrop(b,p){b.drawImage(blurredPhoto(p),0,0,720,1280)}
function framing(s){
  return !s.whole||s.p.fit==='native';
}
function cropScale(s){return framing(s)?s.p.zoom||1:1}
// Work in fractions of the original image. Both canvases and the encoder
// use the same rectangle, independent of the decoded image resolution.
function cropGeometry(im,W,H,p,scale){
  const k=Math.max(W/im.width,H/im.height)*scale;
  const width=im.width*k,height=im.height*k;
  const extentX=Math.max(0,(width-W)/2),extentY=Math.max(0,(height-H)/2);
  const x=Math.max(-extentX,Math.min(extentX,(.5-(p.fx??.5))*width));
  const y=Math.max(-extentY,Math.min(extentY,(.5-(p.fy??.5))*height));
  return {x,y,width,height,extentX,extentY};
}
function paintCrop(b,im,W,H,p,scale){
  const {x,y,width,height}=cropGeometry(im,W,H,p,scale);
  const dw=Math.min(width,W),dh=Math.min(height,H);
  if(scale<1){
    b.save();b.translate(-W/2,-H/2);cover(b,blurredPhoto(p),W,H);b.restore();
  }
  const sx=Math.max(0,((width-dw)/2-x)/width),sy=Math.max(0,((height-dh)/2-y)/height);
  b.drawImage(im,sx*im.width,sy*im.height,dw/width*im.width,dh/height*im.height,-dw/2,-dh/2,dw,dh);
}
function layer(b,i,t){
  let {p,X,Y,W,H,angle,card,pad,whole,base,move,enter }=shots[i],im=p.im;
  if(!p.v)im=p.hq||p.im;
  if(p.v)im=i===displayIndex&&t*p.slot*clipRate(p)<sourceLength(p)?(p.v.readyState>=2?p.v:p.im):p.still;
  const e=ease(t/Math.min(.48,.38/(at(i+1)-at(i)))),v=1-e;
  const u=t*t*(3-2*t),amount=+$('power').value/100;
  const progress=move==='out'?1-u:move==='in'?u:0;
  const z=1+amount*progress;
  b.save();
  if(i>0&&enter!=='cut'&&v>0)b.globalAlpha=enter==='fade'?e:.12+.88*e;
  if(base&&(whole||v>0&&enter!=='cut'))backdrop(b,p);
  if(enter==='left')X-=118*v;
  if(enter==='right')X+=118*v;
  if(enter==='up')Y+=144*v;
  if(enter==='down')Y-=144*v;
  if(enter==='tilt'){angle+=(i%2?-1:1)*.145*v;Y+=73*v}
  if(enter==='pop'){W*=1-.21*v;H*=1-.21*v}
  if(whole){
    // Grow the entire photo within its available rectangle, keeping all corners in frame.
    let within=move==='off'?1:z/(1+amount);
    W*=within;H*=within;
    let c=Math.abs(Math.cos(angle)),s=Math.abs(Math.sin(angle));
    const limit=Math.min(1,720/(c*W+s*H),1280/(c*H+s*W));
    W*=limit;H*=limit;
    const dx=(c*W+s*H)/2,dy=(c*H+s*W)/2;
    X=Math.max(dx,Math.min(720-dx,X));Y=Math.max(dy,Math.min(1280-dy,Y));
  }
  b.translate(X,Y);b.rotate(angle);
  if(pad){
    b.save();b.fillStyle=+$('edge').value===2?'#141415':'#fffaf0';
    b.shadowColor='#0004';b.shadowBlur=16;b.shadowOffsetY=6;
    b.fillRect(-W/2-pad,-H/2-pad,W+pad*2,H+pad*2+(card?22:0));b.restore();
  }
  if(!framing(shots[i]))b.drawImage(im,-W/2,-H/2,W,H);
  else paintCrop(b,im,W,H,p,(p.zoom||1)*(whole?1:z));
  b.restore();
}
function stack(i,t){
  if(cache.width!==$('c').width){cache.width=$('c').width;cache.height=$('c').height;last=-1}
  if(last>=i)last=-1;
  let b=cache.getContext('2d',{willReadFrequently:true});b.setTransform(cache.width/720,0,0,cache.width/720,0,0);
  if(last===-1){b.fillStyle='#1c2926';b.fillRect(0,0,720,1280)}
  while(last<i-1)layer(b,++last,1);
  if(i)g.drawImage(cache,0,0,720,1280);
  layer(g,i,t);
}
const faces=[
 ['Majalah','italic ','Georgia, serif'],['Minimal','bold ','Arial, sans-serif'],['Mesin tik','','monospace'],
 ['Playfair Display · elegan','','Album3'],['Caveat · tulisan tangan','','Album4'],['Bebas Neue · poster','','Album5'],
 ['Fraunces · retro','','Album6'],['Poppins · tebal','','Album7'],['Bodoni Moda · klasik','','Album8'],
 ['DM Mono · miring','','Album9'],['Nunito · bulat','','Album10'],['Space Grotesk · modern','','Album11']
];
for(let i=0;i<faces.length;i++)$('font').add(new Option(faces[i][0],i));
function fontAt(size){const [,style,family]=faces[+$('font').value];return style+size+'px '+family}
function updateSample(){
  $('fontDemo').style.font=fontAt(28);
  $('fontDemo').textContent=[$('titleText').value,$('caption').value].filter(x=>x.trim()).join('  ')||$('ending').value||'Ceritaku 2026';
}
function textLine(text,y,size,width,spacing=0){
  g.textAlign='center';g.textBaseline='middle';g.letterSpacing=spacing+'px';g.font=fontAt(size);
  let tw=g.measureText(text).width;
  if(tw>width)g.font=fontAt(Math.max(12,size*width/tw));
  g.fillText(text,360,y,width);
}
function titles(i,t){
  const intro=t<Math.min(1.32,T()*.32),end=!intro&&T()-t<=Math.min(.98,T()*.24);
  const text=intro?$('titleText').value:end?$('ending').value:shots[i].m%3===0?$('caption').value:'';
  g.save();g.fillStyle='#fffef6';g.shadowColor='#0009';g.shadowBlur=9;g.shadowOffsetY=2;
  if(text.trim()){
    const big=intro||end;
    if(big){g.fillStyle='#0002';g.fillRect(0,0,720,1280);g.fillStyle='#fffef6'}
    textLine(text,big?646:720,intro?126:end?68:32,620,big?2:3);
  }
  if(on('decor')){
    g.textAlign='right';g.letterSpacing='0px';g.font='19px monospace';g.fillText(String(i+1).padStart(2,'0')+' / '+String(photos.length).padStart(2,'0'),672,1194);
    g.translate(63,88);g.rotate(.16*Math.sin(t*3));
    for(let [x,y,r] of [[0,0,21],[24,-15,8]]){g.beginPath();g.moveTo(x,y-r);for(let d=0;d<4;d++){let u=d*Math.PI/2;g.quadraticCurveTo(x,y,x+r*Math.cos(u),y+r*Math.sin(u))}g.fill()}
  }
  g.restore();
}
// An illustrated cover for the empty editor. It never becomes part of an export.
let lakeCover;
function blueLake(){
  const c=document.createElement('canvas');c.width=720;c.height=1280;
  const b=c.getContext('2d');
  let seed=4428;
  const rnd=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296};
  const grad=(y,h,...colors)=>{
    const g=b.createLinearGradient(0,y,0,h);
    colors.forEach((color,i)=>g.addColorStop(i/(colors.length-1),color));return g;
  };
  const box=(col,x,y,w,h)=>{b.fillStyle=col;b.fillRect(x,y,w,h)};
  const path=(col,d)=>{b.fillStyle=col;b.fill(new Path2D(d))};
  const dot=(col,x,y,r)=>{b.fillStyle=col;b.beginPath();b.arc(x,y,r,0,Math.PI*2);b.fill()};
  const line=(col,d,w)=>{b.strokeStyle=col;b.lineWidth=w;b.stroke(new Path2D(d))};
  box(grad(0,755,'#1144a1','#338cec','#79ccf9','#ffe7ba'),0,0,720,760);
  for(let i=0;i<120;i++)dot('#fff9',rnd()*720,rnd()*362,rnd()*1.7);
  const glow=b.createRadialGradient(446,576,25,446,576,265);
  glow.addColorStop(0,'#fff7c8');glow.addColorStop(.46,'#ffe8a663');glow.addColorStop(1,'#ffe6aa00');
  box(glow,0,0,720,790);
  dot('#fffacb',446,576,95);
  const cloud=(x,y,s)=>{
    b.save();b.translate(x,y);b.scale(s,s);
    path('#fff8e8','M-153 0Q-136 -8 -109 -7Q-92 -29 -74 -24C-74 -67 -37 -79 -19 -71C-12 -114 57 -115 62 -68Q95 -76 104 -48Q145 -49 149 -12L238 0Z');
    path('#cde7ff','M-105 0Q-82 -16 -61 -11Q-37 -51 -7 -34Q38 -95 71 -54Q92 -53 96 -30Q112 -38 119 -18L216 0Z');
    box('#ffffedbf',-196,6,241,5);box('#ffffed99',2,17,120,3);b.restore();
  };
  cloud(-18,435,1.25);cloud(711,383,1.25);cloud(147,521,.47);cloud(608,547,.55);cloud(182,414,.24);
  for(const [x,y,r,a] of [[215,382,1.1,-.15],[260,418,.68,.14],[315,361,.79,-.36],[549,463,.65,.08],[579,431,.46,-.25]]){
    b.save();b.translate(x,y);b.rotate(a);b.scale(r,r);path('#16457f','M-26 -7Q-8 -8 0 2Q10 -11 27 -7Q9 -5 0 9Q-9 -3 -26 -7');b.restore();
  }
  // Fine broken ridgelines keep the silhouette softer than a flat polygon.
  function hill(color,pts,base,rough){
    b.beginPath();b.moveTo(pts[0][0],base);
    const segment=(x,y,u,v,k)=>{
      if(u-x<3){b.lineTo(u,v);return}
      let i=(x+u)/2,j=(y+v)/2+(rnd()-.5)*k;
      segment(x,y,i,j,k*.60);segment(i,j,u,v,k*.60);
    };
    b.lineTo(...pts[0]);
    for(let i=1;i<pts.length;i++)segment(...pts[i-1],...pts[i],rough);
    b.lineTo(pts.at(-1)[0],base);b.closePath();b.fillStyle=color;b.fill();
  }
  hill(grad(490,760,'#80b4ec','#c0e3fa'),[[-5,569],[58,507],[136,572],[213,608],[260,651],[328,627],[392,666],[476,644],[510,607],[564,621],[661,516],[728,478]],760,30);
  hill(grad(520,759,'#3569c2','#88c7ef'),[[-5,529],[64,587],[142,607],[231,675],[326,690],[399,715],[492,665],[573,649],[662,606],[725,556]],759,30);
  hill('#3378bd',[[-5,608],[54,631],[101,661],[194,667],[296,723],[384,760]],763,18);
  hill('#2560a7',[[445,760],[527,707],[566,706],[649,637],[727,608]],763,17);
  box(grad(755,1280,'#99def7','#4caef2','#156bcf','#0d326e'),0,755,720,525);
  for(let i=0;i<1300;i++){
    const y=757+Math.pow(rnd(),1.65)*520,x=rnd()*720;
    box(rnd()>.48?'#bdffff40':'#0e4d9636',x,y,8+(y-730)*rnd()*.22,1+rnd()*3);
  }
  for(let i=0;i<150;i++){
    const y=756+Math.pow(rnd(),1.5)*295;
    box(i%3?'#fff6bac9':'#fff7d7',444+(rnd()-.5)*(68+(y-740)*.67)-18,y,rnd()*46+7,rnd()*3+1);
  }
  function pine(x,y,s,color){
    b.save();b.translate(x,y);b.scale(s,s);box(color,-1.5,-112,3,112);
    for(let i=0;i<10;i++){
      const h=116-i*9,k=6+i*2.2;
      for(const dir of [-1,1]){
        b.beginPath();b.moveTo(0,-h-12);
        for(let j=1;j<11;j++)b.lineTo(dir*k*j*.105,-h-12+j*2.7+rnd()*7);
        b.lineTo(0,-h+9);b.closePath();b.fillStyle=color;b.fill();
      }
    }
    b.restore();
  }
  hill('#13457e',[[-2,659],[130,734],[219,752],[263,771]],774,16);
  for(let i=0;i<85;i++){const x=rnd()*242;pine(x,Math.min(768,670+x*.52),(.13+rnd()*.36)*(1-x/289),'#13457e')}
  hill('#103d77',[[523,778],[599,748],[720,671]],781,11);
  for(let i=0;i<57;i++){const x=rnd()*178;pine(720-x,Math.min(778,685+x*.63),(.14+rnd()*.41)*(1-x/209),'#103d77')}
  b.save();b.translate(329,896);
  path('#24548982','M-97 13L78 15L16 29L-58 26ZM-78 37H40L-33 45Z');
  path('#f8f2d9','M-7 -181Q-12 -100 -78 -29L-7 -29Z');
  path('#fffcef','M1 -169L72 -29Q33 -38 1 -26Z');
  path('#ffe0a4','M-8 -157Q-18 -80 -76 -30Q-25 -57 -8 -115Z');
  box('#0c385e',-5,-197,4,184);
  path('#ef7957','M-1 -196L39 -187L-1 -176Z');
  path('#153b6a','M-103 -19L95 -19L71 2L-65 2Z');
  box('#fffde2',-101,-22,198,6);
  for(let i=0;i<36;i++)box('#fffbe680',rnd()*150-82,11+rnd()*67,9+rnd()*13,2);
  b.restore();
  hill('#082a57',[[0,997],[74,1018],[137,1106],[224,1142],[342,1210],[548,1154],[720,953]],1281,22);
  hill('#0b3165',[[404,1171],[553,1096],[623,1049],[728,1012]],1290,19);
  for(let i=0;i<74;i++){
    let x=rnd()*228;
    pine(i%2?x:720-x,1030+x*.76,(.1+rnd()*.98)*(1.3-x/212),'#082954');
  }
  for(const p of [[-10,1080,2.85],[65,1100,1.91],[126,1117,1.13],[693,1148,2.9],[624,1116,1.63],[593,1121,1.1]])pine(...p,'#051e46');
  box(grad(970,1280,'#061e4400','#061e44'),0,970,720,315);
  for(let i=0;i<52000;i++)box(i%2?'#ffffff19':'#132d5e13',rnd()*720,rnd()*1280,1.1,1.3);
  b.strokeStyle='#ffffff93';b.lineWidth=2;b.strokeRect(25,25,670,1230);
  return c;
}
function placeholder(){
  lakeCover??=blueLake();g.drawImage(lakeCover,0,0);
  g.save();g.fillStyle='#fff';g.shadowColor='#14408659';g.shadowBlur=12;
  if($('titleText').value)textLine($('titleText').value,200,145,580,1);
  g.textAlign='center';g.textBaseline='middle';g.letterSpacing='0px';
  g.font='63px Album4';g.fillText($('caption').value||'Bingkai Biru',360,1153,532);
  g.restore();
}
function render(i,t,time){
  displayIndex=i;
  g.save();g.scale($('c').width/720,$('c').width/720);
  g.fillStyle='#192e29';g.fillRect(0,0,720,1280);
  if(!photos.length){placeholder();g.restore();return}
  if(N()>=9)stack(i,t);
  else{
    let from=shots[i].start;
    if(from>0&&from===i&&shots[i].enter!=='cut'&&t<.5)from=shots[i-1].start;
    for(let k=from;k<=i;k++)layer(g,k,k===i?t:1);
  }
  titles(i,time);g.restore();
}
function info(s){return [framing(s)&&Math.abs(cropScale(s)-1)>.0001?'Crop '+Math.round(cropScale(s)*100)+'%':s.whole?'Utuh':'Penuhi',zoomNames[s.move],entranceNames[s.enter]].join(' · ')+' · '+fmt(s.p.slot)+' dtk'}
function mirror(){
  const c=$('miniCanvas');c.getContext('2d').drawImage($('c'),0,0,c.width,c.height);
}
function draw(){
  $('seek').value=pos;$('time').textContent=fmt(pos)+' / '+fmt(T())+' dtk';
  let i=active(),thumb=$('list').children[i];keepNear(i);syncVideo(i);
  if(thumb!==highlight){highlight?.classList.remove('current');highlight=thumb;thumb?.classList.add('current')}
  if(photos.length){
    $('editFoto').textContent=(photos[i].v?'Atur video ':'Atur foto ')+(i+1)+' / '+photos.length;
    $('activeInfo').textContent=info(shots[i]);
    $('prev').disabled=loading||i===0;$('next').disabled=loading||i===photos.length-1;
  }
  render(i,photos.length?clamp((pos-at(i))/(at(i+1)-at(i))):0,pos);
  if(edited)mirror();
}
function updateTimeBadges(){
  if(photos.length!==shots.length)return;
  for(const s of shots){
    const b=$('list').children[s.i];
    if(!b)continue;
    b.title=(s.i+1)+'. '+s.p.name+'  ·  '+info(s);
    b.setAttribute('aria-label','Atur '+b.title);
    const flag=b.querySelector('em');
    if(!flag)continue;
    const custom=adjusted(s.p);
    flag.hidden=!s.p.v&&!custom;flag.classList.toggle('special',custom);
    flag.textContent=custom&&s.p.durationMode==='beats'?pulse(s.p.customBeats).label+' ♫':
      (s.p.slot>=10?Math.round(s.p.slot):shortNumber(s.p.slot))+'s';
  }
}
function updateEffects(){
  prepare();
  const n=photos.length,z=shots.filter(s=>s.move!=='off').length,a=shots.filter(s=>s.enter!=='cut').length;
  $('fitHelp').textContent={
    auto:'Foto dan video yang terlalu lebar atau tinggi untuk bingkainya akan tampil utuh.',
    whole:'Proporsi asli terjaga. Saat memenuhi layar, ruang kosong diberi latar buram.',
    fill:'Tepi gambar bisa terpotong. Klik gambar untuk mengatur titik fokus.'
  }[$('fit').value];
  $('stats').textContent=n?z+' zoom · '+a+' animasi masuk':'Efek acak sebagian';
  $('shuffleNote').textContent=n?'Urutan dan pilihan manual tetap.':'Sisanya langsung muncul.';
  const hasAuto=photos.some(p=>(+$('motion').value>0&&orDefault(p.move,'default')==='default')||(mixMode()&&orDefault(p.enter,'default')==='default'));
  $('reroll').disabled=n<2||!hasAuto;
  if(n===1)$('shuffleNote').textContent='Klik gambar untuk memilih efek.';
  if(n>1&&!hasAuto)$('shuffleNote').textContent='Aktifkan efek acak atau zoom otomatis.';
  shots.forEach(s=>{
    let b=$('list').children[s.i];
    if(!b)return;
    const badge=b.querySelector('i');
    badge.textContent=s.i+1;
    if(s.move!=='off'||s.enter!=='cut'){
      let marks=document.createElement('b');
      marks.textContent=(s.move!=='off'?'Z':'')+(s.enter!=='cut'?'A':'');
      badge.append(marks);
    }
  });
  updateTimeBadges();
  $('photoHint').textContent=n?'Ketuk satu gambar untuk mengeditnya. Untuk edit bersama, buka Atur urutan dan pilih beberapa.':'Kamu juga bisa menyeret foto dan video ke sini.';
}
function invalidate(){
  markDirty();
  if(!$('download').hidden)$('status').textContent='Ada perubahan. Ekspor lagi untuk menyimpan versi terbaru.';
  $('download').hidden=true;
}
function refresh(){
  stop();currentPhoto=null;rebuildTime();pos=0;invalidate();$('rolling').hidden=N()<9;
  if(!photos.length)$('status').textContent='Pilih foto atau video untuk mulai.';
  $('reloadPreview').hidden=$('steps').hidden=!photos.length;$('tips').hidden=!!photos.length;
  $('seek').max=T()||1;syncLabels();
  const nv=photos.filter(p=>p.v).length,nf=photos.length-nv;
  $('count').textContent=[nf?nf+' foto':'',nv?nv+' video':''].filter(Boolean).join(' · ')||'0 foto';
  $('add').textContent=photos.length?'Tambah foto & video':'Pilih foto & video';
  $('list').replaceChildren();$('tools').hidden=!photos.length;
  $('arrange').disabled=!photos.length;
  $('sort').disabled=$('mix').disabled=photos.length<2;
  photos.forEach((p,i)=>{
    let b=document.createElement('button');b.innerHTML='<img draggable="false" alt=""><i></i><span title="Hapus foto">×</span>';
    b.firstChild.src=p.thumb;b.draggable=true;
    if(p.v){
      b.classList.add('clip');b.querySelector('span').title='Hapus klip';
    }
    const flag=document.createElement('em');flag.className='videoBadge';flag.hidden=true;b.append(flag);
    b.ondragstart=()=>{if(!loading)drag=i};b.ondragover=e=>e.preventDefault();
    b.ondrop=e=>{
      if(drag==null||loading)return;
      e.stopPropagation();e.preventDefault();const from=drag;drag=null;moveItem(from,i);
    };
    b.ondragend=()=>drag=null;
    b.onclick=e=>{
      if(loading)return;
      const item=photos[i];
      if(e.target.tagName!=='SPAN'){focusPhoto(item);return}
      dispose(item);photos.splice(i,1);assignEffects();refresh();
    };
    $('list').append(b);
  });
  if(photos.some(p=>p.autoEnter==null))assignEffects();
  updateEffects();updateSample();lock(loading);draw();
}
function lock(v){
  loading=v;setProjectButtons();$('reloadPreview').disabled=v;$('options').disabled=v;$('seek').disabled=btn.disabled=$('play').disabled=v||!photos.length;
  if(photos.some(p=>p.decoding))btn.disabled=true;
  $('editFoto').disabled=v;$('prev').disabled=v||active()===0;$('next').disabled=v||active()>=photos.length-1;
}
function jump(k){
  if(!photos.length||loading)return;stop();
  const i=Math.min(photos.length-1,Math.max(0,active()+k));pos=at(i)+(at(i+1)-at(i))*.61;
  draw();reveal(i);savePosition();
}
function reveal(i){
  const item=$('list').children[i],list=$('list');
  if(!item)return;
  let a=item.getBoundingClientRect(),b=list.getBoundingClientRect();
  if(a.left<b.left||a.right>b.right)list.scrollLeft+=a.left-b.left-(list.clientWidth-a.width)/2;
}
$('next').onclick=()=>jump(1);$('prev').onclick=()=>jump(-1);
$('editFoto').onclick=()=>{if(photos.length&&!loading)focusPhoto(photos[active()])};
$('view').onclick=()=>$('c').requestFullscreen?.();
for(const tab of $('tabs').children)tab.onclick=()=>{
  if(!restoring&&!loading&&photos.length)savePosition();
  for(const b of $('tabs').children){
    $(b.dataset.panel).hidden=tab!==b;b.setAttribute('aria-pressed',String(b===tab));
  }
};
let contextOrigin=null;
function trialStop(){
  cancelAnimationFrame(trial);trial=0;pauseClip();stopAudio();
  if(contextOrigin!=null){pos=contextOrigin;contextOrigin=null;last=-1}
  $('contextPlay').textContent='▷ Coba transisi';$('replay').textContent=edited?.v?'▷ Putar klip':'▷ Coba gerakan';
}
// Listen to the real cut in place, then return to the selected item.
$('contextPlay').onclick=()=>{
  if(!edited)return;
  const wasContext=contextOrigin!=null;
  trialStop();
  if(wasContext){draw();return}
  const i=photos.indexOf(edited);
  const begin=Math.max(0,at(i)-1),until=Math.min(T(),at(i+1)+1);
  contextOrigin=pos;
  startAudio(null,begin,until);
  const now=performance.now();
  $('contextPlay').textContent='Ⅱ Hentikan';
  function step(stamp){
    pos=audioOrigin!=null&&ctx?.state==='running'?Math.max(begin,ctx.currentTime-audioOrigin):begin+Math.max(0,stamp-now)/1000;
    if(pos>=until){trialStop();draw();return}
    draw();trial=requestAnimationFrame(step);
  }
  trial=requestAnimationFrame(step);
};
function tryShot(){
  if(!edited)return;
  trialStop();let now=performance.now(),i=photos.indexOf(edited);
  if(edited.v)startAudio(null,at(i),at(i+1),edited);
  $('replay').textContent='Ⅱ Jeda';
  function step(stamp){
    let t=clamp((stamp-now)/(1000*edited.slot));
    pos=at(i)+(at(i+1)-at(i))*Math.min(.9999,t);
    syncVideo(i);render(i,t,pos);mirror();
    if(t<1)trial=requestAnimationFrame(step);
    else{trialStop();draw()}
  }
  trial=requestAnimationFrame(step);
}
$('replay').onclick=()=>{if(trial){trialStop();draw()}else tryShot()};
function syncEditor(){
  const p=edited,i=photos.indexOf(p),s=shots[i];
  $('moveNumber').max=photos.length;$('moveNumber').value=i+1;
  $('photoTitle').textContent=(p.v?'Video ':'Foto ')+(i+1)+' dari '+photos.length;
  $('oneFit').value=p.fit||'default';$('oneFit').options[0].textContent='Ikuti album · '+(s.inherited?'Utuh':'Penuhi');
  $('oneMotion').value=p.move||'default';$('oneArrival').value=p.enter||'default';
  $('oneHint').textContent=framing(s)?'Buka Crop & zoom untuk memperbesar, memperkecil, atau menggeser gambar.':'Gambar tampil utuh. Buka Crop & zoom untuk mengatur bagiannya.';
  $('placeBox').hidden=N()<9||!i;$('place').value=p.place??-1;
  $('miniInfo').textContent=info(s);$('beforePic').disabled=!i;$('afterPic').disabled=i===photos.length-1;
  $('replay').disabled=!p.v&&s.move==='off'&&s.enter==='cut';displayClip(p);
}
// The picker only swaps the image. Effects and timing belong to the slot.
let previousImage=null,replaceRequest=null,pickerTarget=null;
function replaceFeedback(message='',error=false){
  $('replacePanel').dataset.error=String(error);
  $('replaceMessage').textContent=message;
  $('undoReplace').hidden=!previousImage;
}
function finishReplace(){
  replaceRequest=null;
  $('editDetails').inert=$('editModes').inert=false;
  $('replacePanel').removeAttribute('aria-busy');
}
function clearReplace(){
  previousImage=pickerTarget=null;
  $('replaceFile').value='';
  finishReplace();replaceFeedback();
  $('replaceThumb').removeAttribute('src');$('replaceName').textContent='';
}
function showPhotoFile(p){
  $('replacePanel').hidden=!!p.v;
  if(p.v)return;
  $('replaceName').textContent=p.name;
  $('replaceName').title=p.name;
  $('replaceThumb').src=p.thumb;
}
async function swapPhoto(target,file,undo=false){
  if(!file||!target||target.v||edited!==target||loading||replaceRequest||!$('focusBox').open)return;
  const index=photos.indexOf(target);
  if(index<0)return;
  trialStop();draw();
  const task=replaceRequest={};
  $('replacePanel').setAttribute('aria-busy','true');
  $('editDetails').inert=$('editModes').inert=true;
  replaceFeedback('Menyiapkan foto…');
  let next;
  try{
    next=undo?await readStill(previousImage):await photoItem(file);
  }catch{
    if(task===replaceRequest){
      finishReplace();
      replaceFeedback('Foto tidak terbaca. Foto sebelumnya tetap dipakai. Coba JPG atau PNG.',true);
      $('replacePhoto').focus({preventScroll:true});
    }
    return;
  }
  // Closing the dialog or changing the selection cancels an in-flight decode.
  if(task!==replaceRequest||!$('focusBox').open||edited!==target||photos[index]!==target){
    dispose(next);
    if(task===replaceRequest){finishReplace();replaceFeedback()}
    return;
  }
  applyItem(next,target);
  // Keep one undo while this editor is open without retaining a decoded original.
  previousImage=undo?null:{file:target.file,dims:target.dims,thumb:target.thumb};
  photos[index]=next;edited=next;
  $('list').children[index].firstChild.src=next.thumb;
  showPhotoFile(next);
  finishReplace();dispose(target);
  invalidate();updateEffects();syncEditor();draw();
  replaceFeedback(undo?'Foto sebelumnya dipakai kembali.':'Foto diganti. Durasi tetap.');
  $('replacePhoto').focus({preventScroll:true});
}
$('replacePhoto').onclick=()=>{
  if(!edited||edited.v||replaceRequest||loading)return;
  trialStop();draw();pickerTarget=edited;
  $('replaceFile').value='';
  $('replaceFile').click();
};
$('replaceFile').onchange=e=>{
  const target=pickerTarget,file=e.target.files?.[0];
  pickerTarget=null;e.target.value='';
  if(file)swapPhoto(target,file);
};
$('replaceFile').oncancel=()=>{pickerTarget=null};
$('undoReplace').onclick=()=>{if(previousImage)swapPhoto(edited,previousImage.file,true)};
function focusPhoto(p){
  if(!p||loading)return;
  stop();trialStop();
  if(edited!==p)clearReplace();
  edited=p;showPhotoFile(p);
  const i=photos.indexOf(p);pos=at(i)+(at(i+1)-at(i))*(p.v ? .1 : .61);
  syncEditor();draw();reveal(i);savePosition();
  if(!$('focusBox').open){showTool('edit');$('focusBox').showModal()}
  $('focusBox').scrollTop=0;
}
function revisePhoto(changes,preview=false){
  if(!edited)return;
  trialStop();Object.assign(edited,changes);invalidate();updateEffects();syncEditor();draw();
  if(preview&&!$('replay').disabled)tryShot();
}
$('oneFit').onchange=e=>revisePhoto({fit:e.target.value,zoom:1,fx:.5,fy:.5});
$('oneMotion').onchange=e=>revisePhoto({move:e.target.value},true);
$('oneArrival').onchange=e=>revisePhoto({enter:e.target.value},true);
$('place').onchange=e=>revisePhoto({place:+e.target.value});
$('center').onclick=()=>{
  if(!edited)return;
  delete edited.durationMode;delete edited.customSeconds;delete edited.customBeats;
  if(edited.v){edited.useSound=false;edited.soundError=false;trimClip(0,Math.min(3,edited.duration))}
  else setDuration('auto');
  revisePhoto({place:-1,fit:'default',move:'default',enter:'default',fx:.5,fy:.5,zoom:1});
};
$('beforePic').onclick=()=>focusPhoto(photos[photos.indexOf(edited)-1]);
$('afterPic').onclick=()=>focusPhoto(photos[photos.indexOf(edited)+1]);
$('ok').onclick=()=>$('focusBox').close();
$('focusBox').onclose=()=>{trialStop();clearReplace();endTools();edited=null;draw();savePosition()};
function changeAlbum(shuffle=false){
  stop();invalidate();rebuildTime();if(shuffle)assignEffects(shuffle);
  $('powerTxt').textContent=$('power').value+'%';$('scaleTxt').textContent=$('stackScale').value+'%';
  $('rolling').hidden=N()<9;$('seek').max=T()||1;pos=Math.min(pos,T());
  syncLabels();
  updateEffects();updateSample();draw();
}
$('reroll').onclick=()=>{changeAlbum(true);$('shuffleNote').textContent='Efek diacak. Urutan foto tetap.'};
for(const id of ['fit','motion','arrival','stackScale','power','edge','rhythm','speed','styleMode','rotate','paper','decor','loop']){
  $(id).oninput=()=>changeAlbum(['motion','arrival'].includes(id)?id:false);
}
$('res').onchange=()=>{
  const w=+$('res').value;$('c').width=w;$('c').height=w*16/9;
  $('size').textContent='9 : 16 • '+w+' × '+$('c').height;changeAlbum();
};
for(const id of ['titleText','caption','ending','font']){
  $(id).oninput=()=>{
    stop();invalidate();updateSample();
    if(id==='titleText')pos=0;
    if(id==='ending')pos=Math.max(0,T()-.1);
    if(id==='caption'){
      let left=Math.min(1.32,T()*.32),right=T()-Math.min(.98,T()*.24);
      let first=shots.find(s=>s.m%3===0&&at(s.i+1)>left&&at(s.i)<right);
      if(first)pos=(Math.max(at(first.i),left)+Math.min(at(first.i+1),right))/2;
    }
    draw();
  };
}
$('addFont').onclick=()=>$('fontFile').click();
$('fontFile').onchange=async e=>{
  const file=e.target.files[0];if(!file)return;
  e.target.value='';stop();lock(true);
  try{
    const name='VinaLocal'+faces.length;
    const font=await new FontFace(name,await file.arrayBuffer()).load();
    document.fonts.add(font);customFonts.push({file,face:font,name});faces.push([file.name,'',name]);
    $('font').add(new Option(file.name,faces.length-1));$('font').value=faces.length-1;
    $('fontNote').textContent='Font dari perangkatmu ikut disimpan dalam proyek.';
    $('font').oninput();
  }catch{$('fontNote').textContent='Font tidak terbaca. Coba berkas TTF, OTF, WOFF, atau WOFF2.'}
  finally{lock(false)}
};
const localFonts=Promise.allSettled(faces.slice(3).map((_,i)=>document.fonts.load('32px Album'+(i+3))));
localFonts.then(()=>{if(!playing&&!trial)draw()});
function stop(){cancelAnimationFrame(frame);playing=false;audioOrigin=null;pauseClip();stopAudio();$('play').textContent='▷ Putar'}
// Keep a small preview per file, plus a bounded window of decoded originals.
const sharpImages=new Map(),maxDecoded=10;
let wanted=new Set(),currentPhoto=null,loadQueue=[],jobs=0,paintPending=0;
const scratch=document.createElement('canvas');
function shrinkTo(im,longest,area=Infinity){
  const w=im.naturalWidth||im.width,h=im.naturalHeight||im.height;
  const k=Math.min(1,longest/Math.max(w,h),Math.sqrt(area/(w*h)));
  return [Math.max(1,Math.round(w*k)),Math.max(1,Math.round(h*k))];
}
function onto(canvas,im,dimensions){
  [canvas.width,canvas.height]=dimensions;
  const b=canvas.getContext('2d',{willReadFrequently:true});
  if(!b||b.isContextLost?.())throw Error('Kanvas tidak tersedia');
  b.imageSmoothingQuality='high';b.drawImage(im,0,0,canvas.width,canvas.height);
}
async function openBitmap(file,resize){
  const opts={imageOrientation:'from-image'};
  if(resize)Object.assign(opts,{resizeWidth:resize[0],resizeHeight:resize[1],resizeQuality:'high'});
  try{return await createImageBitmap(file,opts)}
  catch{
    const url=URL.createObjectURL(file),pic=new Image();
    try{
      pic.src=url;await pic.decode();
      const temp=document.createElement('canvas');onto(temp,pic,resize||shrinkTo(pic,2160,2400000));
      return await createImageBitmap(temp);
    }finally{URL.revokeObjectURL(url)}
  }
}
async function photoItem(file){
  const original=await openBitmap(file);
  try{
    const dims=shrinkTo(original,2160,2250000);
    onto(scratch,original,shrinkTo(original,224,40000));
    const thumb=scratch.toDataURL('image/jpeg',.83),im=await createImageBitmap(scratch);
    return {im,file,name:file.name,thumb,dims};
  }finally{original.close();scratch.width=1;scratch.height=1}
}
function releaseStill(p){
  if(!p)return;
  p.removed=true;wanted.delete(p);sharpImages.delete(p);
  p.hq?.close();p.im?.close?.();p.hq=null;p.bg=null;
}
function evictPhotos(){
  while(sharpImages.size>maxDecoded){
    let victim;
    for(const item of sharpImages.keys())if(!wanted.has(item)){victim=item;break}
    victim??=sharpImages.keys().next().value;sharpImages.delete(victim);
    victim.hq?.close();victim.hq=null;
  }
}
function requestPaint(p){
  if(offline||playing||trial||!wanted.has(p)||paintPending)return;
  paintPending=requestAnimationFrame(()=>{
    paintPending=0;
    if(!playing&&!trial&&!offline&&shots.length===photos.length&&shots.length){
      last=-1;redrawPaused();
    }
  });
}
async function sharp(p){
  if(!p||p.v||!p.dims||p.removed||p.hq)return;
  if(p.decodingImage)return p.decodingImage;
  p.decodingImage=(async()=>{
    try{
      const hq=await openBitmap(p.file,p.dims);
      if(p.removed||!wanted.has(p)){hq.close();return}
      p.hq=hq;sharpImages.set(p,true);evictPhotos();requestPaint(p);
    }catch{p.reduced=true}
    finally{p.decodingImage=null}
  })();
  return p.decodingImage;
}
function fillWindow(){
  while(jobs<2&&loadQueue.length){
    const p=loadQueue.shift();if(!wanted.has(p)||p.hq||p.decodingImage||p.removed)continue;
    jobs++;sharp(p).finally(()=>{jobs--;fillWindow()});
  }
}
function keepNear(i,force=false){
  if(!force&&currentPhoto===photos[i])return;
  currentPhoto=photos[i]||null;
  const near=[0,1,-1,2,-2,3,-3,4,5].map(k=>photos[i+k]).filter(p=>p&&!p.v&&!p.removed);
  wanted=new Set(near);loadQueue=near.filter(p=>!p.hq);
  evictPhotos();fillWindow();
}
$('c').addEventListener('contextlost',()=>{
  $('status').textContent='Memulihkan pratinjau…';
});
$('c').addEventListener('contextrestored',()=>{
  last=-1;currentPhoto=null;draw();$('status').textContent='Pratinjau siap.';
});
$('reloadPreview').onclick=()=>{
  if(loading)return;
  stop();last=-1;currentPhoto=null;cache.width=1;cache.height=1;
  const c=$('c');c.width=c.width;
  for(const p of photos){p.bg=null;p.hq?.close();p.hq=null}
  sharpImages.clear();
  $('status').textContent='Pratinjau dimuat ulang. Urutan dan pengaturan tetap sama.';
  draw();
};
async function add(fs){
  if(loading||!fs.length)return;
  stop();lock(true);importing=true;let names=[],n=0;
  if(db&&!sessionError)setDraftState('busy','Menyiapkan media…');
  const first=!photos.length;
  for(const f of fs){
    const message='Menyiapkan media '+(++n)+' dari '+fs.length;
    $('status').textContent=message;$('add').textContent=message;
    try{
      const isVideo=f.type.startsWith('video/')||/\.(mp4|m4v|webm|mov|mkv|avi|3gp)$/i.test(f.name);
      const p=isVideo?await videoItem(f):await photoItem(f);
      photos.push(p);
      if(first&&photos.length===1){refresh();$('add').textContent=message}
      if(n%12===0)markDirty();
      if(db&&!sessionError)setDraftState('busy','Menyimpan media '+n+' dari '+fs.length+'…');
    }catch{names.push(f.name)}
    if(n%8===0)await new Promise(r=>setTimeout(r,0));
  }
  importing=false;refresh();lock(false);
  $('status').textContent=names.length?names.length+' file tidak terbaca ('+names.slice(0,2).join(', ')+'). Coba JPG, PNG, MP4 H.264, atau WebM.':'Siap diputar. Klik gambar untuk mengatur bingkai, zoom, atau animasi.';
}

$('add').onclick=()=>$('files').click();$('files').onchange=e=>{add([...e.target.files]);e.target.value=''};
window.ondragover=e=>e.preventDefault();window.ondrop=e=>{e.preventDefault();if(!$('focusBox').open&&e.dataTransfer.files.length)add([...e.dataTransfer.files])};
$('sort').onclick=()=>{photos.sort((a,b)=>a.name.localeCompare(b.name,'id',{numeric:true}));refresh()};
$('mix').onclick=()=>{for(let i=photos.length-1;i>0;i--){let j=Math.floor(Math.random()*(i+1));[photos[i],photos[j]]=[photos[j],photos[i]]}refresh()};
$('clearAll').onclick=()=>{if(photos.length&&confirm('Hapus semua foto dan video dari proyek serta simpanan otomatis? Musik dan pengaturan lain tetap ada.')){photos.forEach(dispose);photos=[];refresh()}};
$('seek').oninput=e=>{stop();pos=photos.length?+e.target.value:0;draw();savePosition()};
function run(dest){if(pos>=T())pos=0;playing=true;$('play').textContent='Ⅱ Jeda';startAudio(dest);
start=performance.now()-pos*1000;function tick(){pos=Math.min(T(),audioOrigin!=null&&ctx?.state==='running'?Math.max(0,ctx.currentTime-audioOrigin):(performance.now()-start)/1000);draw();if(rec)$('progress').value=pos/T();if(pos>=T()){stop();if(rec?.state==='recording')rec.stop()}else frame=requestAnimationFrame(tick)}tick()}
$('play').onclick=()=>{if(playing){stop();savePosition()}else run()};
function done(){stop();rec=null;lock(false);$('cancel').hidden=$('progress').hidden=true}
btn.onclick=async()=>{if(loading||!photos.length)return;stop();lock(true);await localFonts;await document.fonts.ready;pos=0;draw();aborted=false;$('download').hidden=true;try{let stream=$('c').captureStream(30),dest;if(hasSound()){dest=ctx.createMediaStreamDestination();stream.addTrack(dest.stream.getAudioTracks()[0])}
let mime=['video/mp4;codecs='+($('c').width===1080?'avc1.420028':'avc1.42E01F')+(hasSound()?',mp4a.40.2':''),'video/webm;codecs=vp8'+(hasSound()?',opus':''),'video/webm'].find(x=>MediaRecorder.isTypeSupported(x));if(!mime)throw Error();let chunks=[],r=rec=new MediaRecorder(stream,{mimeType:mime,videoBitsPerSecond:$('c').width===1080?12000000:6500000});r.ondataavailable=e=>{if(e.data.size)chunks.push(e.data)};r.onerror=()=>{aborted=true;$('status').textContent='Ekspor gagal. Coba Chrome atau Edge terbaru.'};r.onstop=()=>{stream.getTracks().forEach(t=>t.stop());done();if(aborted)return;if(!chunks.length){$('status').textContent='Video kosong. Coba browser lain.';return}if(url)URL.revokeObjectURL(url);let a=$('download');url=URL.createObjectURL(new Blob(chunks,{type:mime.split(';')[0]}));a.href=url;a.download='Recap.'+(mime.includes('mp4')?'mp4':'webm');a.textContent='Unduh '+a.download;a.hidden=false;$('status').textContent='Video selesai. Simpan sebelum mengubah proyek.';a.click()};
$('cancel').hidden=$('progress').hidden=false;$('status').textContent='Merekam '+fmt(T())+' detik. Tetap di tab ini sampai selesai.';r.start();run(dest)}catch{done();$('status').textContent='Ekspor tidak tersedia. Coba Chrome atau Edge terbaru.'}};
$('cancel').onclick=()=>{if(rec){aborted=true;stop();if(rec.state!='inactive')rec.stop();$('status').textContent='Ekspor dibatalkan.'}};
function waveform(){
let c=$('wave'),b=c.getContext('2d'),d=track.getChannelData(0),step=d.length/c.width;b.clearRect(0,0,c.width,96);b.fillStyle='#164493';
for(let i=0;i<c.width;i+=4){let peak=0;for(let j=Math.floor(i*step);j<Math.min(d.length,(i+4)*step);j+=Math.max(1,Math.floor(step/50)))peak=Math.max(peak,Math.abs(d[j]));b.fillRect(i,47-peak*44,3,2+88*peak)}
if(inSync()){
  b.fillStyle='#60b6fa';let end=-6;
  for(const beat of beatMap.beats){
    const x=(beat+timeShift())/track.duration*c.width;
    if(x-end>=4){b.fillRect(x,0,2,11);b.fillRect(x,85,2,11);end=x}
  }
}
b.fillStyle='#245bfd';b.fillRect(+$('offset').value/track.duration*c.width,0,5,96)}
$('wave').onclick=e=>{$('offset').value=e.offsetX/$('wave').clientWidth*track.duration;$('offset').oninput()};

$('wav').onclick=()=>{let ch=Math.min(2,track.numberOfChannels),n=track.length,hz=track.sampleRate,len=n*ch*2,buf=new ArrayBuffer(44+len),v=new DataView(buf);
function str(i,x){for(let k=0;k<x.length;k++)v.setUint8(i+k,x.charCodeAt(k))}
str(0,'RIFF');str(8,'WAVEfmt ');str(36,'data');for(let [i,x] of [[4,len+36],[16,16],[24,hz],[28,hz*ch*2],[40,len]])v.setUint32(i,x,true);for(let [i,x] of [[20,1],[22,ch],[32,ch*2],[34,16]])v.setUint16(i,x,true);
for(let k=0;k<ch;k++){let d=track.getChannelData(k);for(let i=0;i<n;i++)v.setInt16(44+(i*ch+k)*2,Math.max(-1,Math.min(1,d[i]))*32767,true)}
let a=document.createElement('a');a.href=URL.createObjectURL(new Blob([buf],{type:'audio/wav'}));a.download='Audio-Recap.wav';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),30000)};
// Encode on the video timeline, independently of screen refresh and laptop speed.
const bytes=(...ns)=>Uint8Array.from(ns),u16=n=>bytes(n>>>8,n),u32=n=>bytes(n>>>24,n>>>16,n>>>8,n);
const ascii=s=>new TextEncoder().encode(s),zeros=n=>new Uint8Array(n);
const joinBytes=(...parts)=>{
  const all=new Uint8Array(parts.reduce((n,p)=>n+p.byteLength,0));let off=0;
  for(const p of parts){all.set(p,off);off+=p.byteLength}
  return all;
};
const frameRate=30,audioRate=48000;
function makeMP4(video,audio,width,height){
  const box=(id,...data)=>joinBytes(u32(8+data.reduce((n,p)=>n+p.length,0)),ascii(id),...data);
  const full=(id,flags,...data)=>box(id,u32(flags),...data);
  const matrix=joinBytes(...[65536,0,0,0,65536,0,0,0,1073741824].map(u32));
  const ftyp=box('ftyp',ascii('isom'),u32(512),ascii('isomiso2avc1mp41'));
  const duration=Math.round(video.samples.length*1000/frameRate);
  const mvhd=full('mvhd',0,zeros(8),u32(1000),u32(duration),u32(65536),u16(256),zeros(10),matrix,zeros(24),u32(audio?3:2));
  const videoParts=video.samples.map(s=>s.data),audioParts=audio?audio.samples.map(s=>s.data):[];
  const vlen=videoParts.reduce((a,b)=>a+b.length,0),alen=audioParts.reduce((a,b)=>a+b.length,0);
  if(vlen+alen>4200000000)throw Error('Video terlalu besar');
  const descriptor=(type,...parts)=>{let b=joinBytes(...parts);return joinBytes(bytes(type,b.length),b)};
  function entry(tr,isAudio){
    let prefix=joinBytes(zeros(6),u16(1));
    if(!isAudio){
      if(!tr.description)throw Error('Konfigurasi video tidak tersedia');
      return box('avc1',prefix,zeros(16),u16(width),u16(height),u32(72<<16),u32(72<<16),zeros(4),u16(1),zeros(32),u16(24),u16(65535),box('avcC',tr.description));
    }
    const decoder=descriptor(4,bytes(0x40,0x15,0,0,0),u32(192000),u32(160000),descriptor(5,tr.description||bytes(0x11,0x90)));
    const esds=full('esds',0,descriptor(3,bytes(0,2,0),decoder,descriptor(6,bytes(2))));
    return box('mp4a',prefix,zeros(8),u16(2),u16(16),zeros(4),u32(audioRate*65536),esds);
  }
  function trackBox(tr,isAudio,offset){
    const rate=isAudio?audioRate:frameRate,step=isAudio?1024:1,len=tr.samples.length;
    const tkhd=full('tkhd',7,zeros(8),u32(isAudio?2:1),zeros(4),u32(duration),zeros(12),u16(isAudio?256:0),zeros(2),matrix,u32(isAudio?0:width*65536),u32(isAudio?0:height*65536));
    const mdhd=full('mdhd',0,zeros(8),u32(rate),u32(len*step),u16(0x55c4),zeros(2));
    const hdlr=full('hdlr',0,zeros(4),ascii(isAudio?'soun':'vide'),zeros(12),ascii(isAudio?'SoundHandler':'VideoHandler'),bytes(0));
    const mh=isAudio?full('smhd',0,zeros(4)):full('vmhd',1,zeros(8));
    const dinf=box('dinf',full('dref',0,u32(1),full('url ',1)));
    const sizes=new Uint8Array(4*len),view=new DataView(sizes.buffer),keys=[];
    tr.samples.forEach((s,i)=>{view.setUint32(4*i,s.data.length);if(!isAudio&&s.key)keys.push(u32(i+1))});
    const stbl=box('stbl',full('stsd',0,u32(1),entry(tr,isAudio)),full('stts',0,u32(1),u32(len),u32(step)),
      full('stsc',0,u32(1),u32(1),u32(len),u32(1)),full('stsz',0,u32(0),u32(len),sizes),
      full('stco',0,u32(1),u32(offset)),isAudio?zeros(0):full('stss',0,u32(keys.length),...keys));
    return box('trak',tkhd,box('mdia',mdhd,hdlr,box('minf',mh,dinf,stbl)));
  }
  const moovAt=offset=>box('moov',mvhd,trackBox(video,false,offset),audio?trackBox(audio,true,offset+vlen):zeros(0));
  const moov=moovAt(ftyp.length+8+moovAt(0).length);
  const stream=new Blob([ftyp,moov,u32(8+vlen+alen),ascii('mdat'),...videoParts,...audioParts],{type:'video/mp4'});
  return stream;
}
function makeWebM(video,audio,width,height){
  const uint=n=>{
    let out=[n&255];while(n>=256){n=Math.floor(n/256);out.unshift(n&255)}
    return bytes(...out);
  };
  function size(n){
    let k=1;while(n>=Math.pow(128,k)-1)k++;
    const a=new Uint8Array(k);for(let i=k-1;i>=0;i--){a[i]=n&255;n=Math.floor(n/256)}
    a[0]|=1<<(8-k);return a;
  }
  const elem=(id,...data)=>joinBytes(uint(id),size(data.reduce((n,p)=>n+p.length,0)),...data);
  const number=(id,n)=>elem(id,uint(n)),word=(id,t)=>elem(id,ascii(t));
  const float=(id,n)=>{let buf=new Uint8Array(8);new DataView(buf.buffer).setFloat64(0,n);return elem(id,buf)};
  const header=elem(0x1a45dfa3,number(0x4286,1),number(0x42f7,1),number(0x42f2,4),number(0x42f3,8),word(0x4282,'webm'),number(0x4287,4),number(0x4285,2));
  const info=elem(0x1549a966,number(0x2ad7b1,1000000),word(0x4d80,'Susun'),word(0x5741,'Susun'),float(0x4489,video.samples.length*1000/frameRate));
  const v=elem(0xae,number(0xd7,1),number(0x73c5,1),number(0x83,1),word(0x86,'V_VP8'),number(0x23e383,Math.round(1e9/frameRate)),elem(0xe0,number(0xb0,width),number(0xba,height)));
  const opus=joinBytes(ascii('OpusHead'),bytes(1,2,56,1,128,187,0,0,0,0,0));
  const a=audio?elem(0xae,number(0xd7,2),number(0x73c5,2),number(0x83,2),word(0x86,'A_OPUS'),elem(0x63a2,audio.description||opus),
    number(0x56aa,6500000),number(0x56bb,80000000),elem(0xe1,float(0xb5,audioRate),number(0x9f,2))):zeros(0);
  const tracks=elem(0x1654ae6b,v,a);
  const segment=[info,tracks],cues=[];
  let offset=info.length+tracks.length,time=0,blocks=[];
  function writeCluster(){
    if(!blocks.length)return;
    let cluster=elem(0x1f43b675,number(0xe7,time),...blocks);
    cues.push(elem(0xbb,number(0xb3,time),elem(0xb7,number(0xf7,1),number(0xf1,offset))));
    segment.push(cluster);offset+=cluster.length;blocks=[];
  }
  const samples=video.samples.concat(audio?.samples||[]).sort((x,y)=>x.ts-y.ts);
  for(const s of samples){
    const ms=Math.round(s.ts/1000);
    if(!s.sound&&s.key&&blocks.length){writeCluster();time=ms}
    blocks.push(elem(0xa3,bytes(s.sound?0x82:0x81),u16(ms-time),bytes(s.key||s.sound?0x80:0),s.data));
  }
  writeCluster();let index=elem(0x1c53bb6b,...cues);segment.push(index);
  return new Blob([header,uint(0x18538067),size(offset+index.length),...segment],{type:'video/webm'});
}
const breathe=()=>new Promise(resolve=>setTimeout(resolve,5));
async function encodeAlbum(mp4){
  const canvas=$('c'),{width,height}=canvas,frames=Math.ceil(T()*frameRate-1e-6);
  const vc={codec:mp4?(width===1080?'avc1.420028':'avc1.42001f'):'vp8',width,height,bitrate:width===1080?12000000:6500000,framerate:frameRate,latencyMode:'realtime'};
  if(mp4)vc.avc={format:'avc'};
  const ac={codec:mp4?'mp4a.40.2':'opus',numberOfChannels:2,sampleRate:audioRate,bitrate:160000};
  if(hasSound()&&(!window.AudioEncoder||!(await AudioEncoder.isConfigSupported(ac)).supported))return null;
  if(!(await VideoEncoder.isConfigSupported(vc)).supported)return null;
  let error,ve,ae,video={samples:[]},audio=hasSound()?{samples:[]}:null;
  const sink=(dest,sound)=>({
    output(chunk,metadata){
      if(metadata?.decoderConfig?.description)dest.description=new Uint8Array(metadata.decoderConfig.description).slice();
      const data=new Uint8Array(chunk.byteLength);chunk.copyTo(data);
      dest.samples.push({data,ts:chunk.timestamp,key:chunk.type==='key',sound});
    },error(err){error=err}
  });
  let lastUI=0;
  async function pump(encoder,ratio){
    if(performance.now()-lastUI>=55){
      $('progress').value=ratio;$('status').textContent='Menyusun video '+(mp4?'MP4':'WebM')+' · '+Math.floor(100*ratio)+'%';
      await breathe();lastUI=performance.now();
    }
    while(encoder.encodeQueueSize>6&&!error&&!aborted)await breathe();
    if(error)throw error;
  }
  try{
    ve=new VideoEncoder(sink(video,false));ve.configure(vc);
    for(let i=0;i<frames;i++){
      if(aborted)return null;
      pos=i/frameRate;
      const index=active(),p=photos[index];
      keepNear(index);
      if(!p.v&&!p.hq)await sharp(p);
      if(p?.v)await frameAt(p.v,clipTime(p,pos-at(index)));
      if(aborted)return null;
      draw();
      let ts=Math.round(i*1e6/frameRate);
      const frame=new VideoFrame(canvas,{timestamp:ts,duration:Math.round((i+1)*1e6/frameRate)-ts,alpha:'discard'});
      try{ve.encode(frame,{keyFrame:i%(2*frameRate)===0})}finally{frame.close()}
      await pump(ve,(i+1)/frames*(audio ? .89 : .99));
    }
    await ve.flush();if(error)throw error;
    if(video.samples.length!==frames||video.samples.some((s,i)=>s.ts!==Math.round(i*1e6/frameRate)))throw Error('Bingkai video tidak lengkap');
    if(audio&&!aborted){
      ae=new AudioEncoder(sink(audio,true));ae.configure(ac);
      const length=frames*audioRate/frameRate,step=mp4?1024:960;
      const mix=new OfflineAudioContext(2,length,audioRate);
      scheduleAudio(mix,mix.destination);
      const soundtrack=await mix.startRendering();
      const channels=[soundtrack.getChannelData(0),soundtrack.getChannelData(1)];
      for(let i=0;i<length;i+=step){
        if(aborted)return null;
        const data=new Float32Array(step*2);
        for(let ch=0;ch<2;ch++)for(let k=0;k<step&&i+k<length;k++)
          data[ch*step+k]=Math.max(-1,Math.min(1,channels[ch][i+k]));
        const pcm=new AudioData({format:'f32-planar',sampleRate:audioRate,numberOfFrames:step,numberOfChannels:2,timestamp:Math.round(i*1e6/audioRate),data});
        try{ae.encode(pcm)}finally{pcm.close()}
        await pump(ae,.89+.1*i/length);
      }
      await ae.flush();if(error)throw error;
      if(!audio.samples.length)throw Error('Audio tidak lengkap');
      let origin=audio.samples[0].ts;
      for(const sample of audio.samples)sample.ts-=origin;
    }
    if(aborted)return null;
    return (mp4?makeMP4:makeWebM)(video,audio,width,height);
  }finally{
    if(ve&&ve.state!=='closed')ve.close();
    if(ae&&ae.state!=='closed')ae.close();
  }
}
function saveMovie(blob){
  if(url)URL.revokeObjectURL(url);
  const a=$('download');url=URL.createObjectURL(blob);
  a.href=url;a.download='Recap.'+(blob.type.includes('mp4')?'mp4':'webm');a.textContent='Unduh '+a.download;
  a.hidden=false;$('status').textContent='Video selesai. Simpan sebelum mengubah proyek.';a.click();
}
let offline=false;
const realTime=btn.onclick,stopRecorder=$('cancel').onclick;
btn.onclick=async()=>{
  if(loading||!photos.length)return;
  stop();lock(true);offline=true;aborted=false;
  $('progress').value=0;$('cancel').hidden=$('progress').hidden=false;$('download').hidden=true;
  $('status').textContent='Menyiapkan ekspor…';
  await localFonts;await document.fonts.ready;await flushPosters();
  let blob=null;
  if(window.VideoEncoder&&window.VideoFrame){
    for(const mp4 of [true,false]){
      if(aborted)break;
      try{blob=await encodeAlbum(mp4)}catch(err){console.info('Encoder',err.message)}
      if(blob)break;
    }
  }
  offline=false;done();
  if(aborted){$('status').textContent='Ekspor dibatalkan.';return}
  if(!blob){realTime();return}
  pos=T();draw();saveMovie(blob);
};
$('cancel').onclick=()=>{
  if(!offline){stopRecorder();return}
  aborted=true;$('status').textContent='Membatalkan ekspor…';
};

// One local project. The timeline and settings are small. Store original media once,
// then commit only new/removable files and the manifest inside a single transaction.
const settingIds=['fit','motion','arrival','power','styleMode','speed','rhythm','stackScale','edge','decor','paper','rotate','titleText','caption','ending','font','autoBeat','beatEvery','videoBeat','beatNudge','volume','offset','loop','res'];
const mediaProps=['fit','move','enter','place','fx','fy','zoom','autoMove','autoEnter','from','len','useSound','durationMode','customSeconds','customBeats'];
const builtinCount=faces.length,defaultPrefs=readPrefs();
const projectDBName='susun-vina-v1:web',headKey='last';
const fileTags=new WeakMap();
const makeTag=()=>crypto.randomUUID?.()||Date.now().toString(36)+'-'+Math.random().toString(36).slice(2);
let db=null,revision=null,knownIds=new Set(),lastMusicFile=null,customFonts=[];
let restoring=true,savePending=false,writing=false,dirty=false,importing=false,interrupted=false,conflict=false,sessionError=false,pausedSave=false;
let failedDraft=null,projectReady=false,needsProgressSave=false,positionTimer=0;
const isActiveDraft=()=>!!(photos.length||lastMusicFile||customFonts.length||Object.keys(defaultPrefs).some(id=>defaultPrefs[id]!==readValue(id)));
const readValue=id=>$(id).type==='checkbox'?$(id).checked:$(id).value;
function readPrefs(){
  const result={};
  for(const id of settingIds)result[id]=$(id).type==='checkbox'?$(id).checked:$(id).value;
  return result;
}
function readPanel(){return $('tabs').querySelector('[aria-pressed="true"]')?.dataset.panel||'effects'}
function setDraftState(mode,label,note=''){
  $('draftLight').dataset.mode=mode;$('draftMessage').textContent=label;
  $('draftNotice').hidden=!note;$('draftNotice').textContent=note;
}
function setProjectButtons(){
  const frozen=loading||restoring||!!photos.find(p=>p.decoding);
  $('saveNow').disabled=frozen||conflict||!!failedDraft;
  $('loadBackup').disabled=frozen||writing||conflict;
  $('backupDraft').disabled=frozen||(!failedDraft&&!isActiveDraft());
  $('resetProject').disabled=frozen||writing||conflict||(!failedDraft&&!isActiveDraft()&&!knownIds.size);
}
function sizeOfDraft(n){return n>=1073741824?(n/1073741824).toFixed(2).replace('.',',')+' GB':(n/1048576).toFixed(1).replace('.',',')+' MB'}
function showSaved(meta,restored=false){
  sessionError=false;
  if(!meta){
    setDraftState('ready','Simpan otomatis aktif');
    $('projectInfo').textContent='Proyek terakhir tersimpan otomatis di browser ini.';
  }else{
    const when=new Date(meta.saved).toLocaleTimeString('id-ID',{hour:'2-digit',minute:'2-digit'});
    const size=meta.assets.reduce((n,a)=>n+a.size,0);
    setDraftState('ok','Tersimpan otomatis · '+when);
    $('projectInfo').textContent=meta.items.length+' media · '+sizeOfDraft(size)+' · Disimpan '+new Date(meta.saved).toLocaleDateString('id-ID')+' pukul '+when+'.';
    if(restored)$('status').textContent='Proyek terakhir dibuka kembali. Kamu bisa langsung melanjutkan editan.';
  }
}
function reportDraftError(err){
  sessionError=true;
  const full=err?.name==='QuotaExceededError'||/quota|space|disk/i.test(err?.message||'');
  if(conflict){
    setDraftState('error','Versi lain sudah tersimpan','Proyek berubah di tab lain. Cadangkan editan tab ini, lalu buka ulang halaman untuk memuat versi terbaru. Penyimpanan otomatis di tab ini dijeda.');
  }else if(failedDraft){
    setDraftState('error','Proyek belum bisa dibuka','Simpanan sebelumnya belum bisa dibaca lengkap dan tetap dipertahankan. Coba buka ulang halaman ini atau gunakan menu Proyek untuk menyimpan cadangan.');
  }else if(full){
    setDraftState('error','Penyimpanan penuh','Perubahan terakhir belum tersimpan. Pilih Proyek → Cadangkan proyek sebelum menutup tab. Setelah ruang tersedia, klik Simpan sekarang.');
  }else{
    setDraftState('error','Belum tersimpan di browser','Penyimpanan otomatis tidak tersedia atau gagal. Gunakan Proyek → Cadangkan proyek sebelum menutup tab, lalu Buka cadangan saat kembali.');
  }
  setProjectButtons();
}
function bundle(){
  const files=new Map(),assets=[];
  function asset(f,p){
    if(!f)return null;
    let id=fileTags.get(f);
    if(!id){id=makeTag();fileTags.set(f,id)}
    if(!files.has(id)){
      assets.push({id,name:f.name,type:f.type,size:f.size,modified:f.lastModified});
      files.set(id,{file:f,thumb:p&&!p.v?p.thumb:undefined,dims:p&&!p.v?p.dims:undefined});
    }
    return id;
  }
  const items=photos.map(p=>{
    const data={id:asset(p.file,p),video:!!p.v};
    for(const k of mediaProps)if(p[k]!==undefined)data[k]=p[k];
    return data;
  });
  const music=asset(lastMusicFile),fonts=customFonts.map(f=>asset(f.file));
  const meta={schema:1,saved:Date.now(),items,music,fonts,assets,settings:readPrefs(),panel:readPanel(),
    time:Math.max(0,Math.min(pos,T())),originalBeats:detectedMap,manualBeats:beatMap?.manual?beatMap:null};
  return {meta,files};
}
function openStore(){
  return new Promise((resolve,reject)=>{
    if(!window.indexedDB){reject(Error('IndexedDB'));return}
    const req=indexedDB.open(projectDBName,1);
    req.onupgradeneeded=()=>{
      const database=req.result;
      database.createObjectStore('project');database.createObjectStore('media');
    };
    req.onerror=()=>reject(req.error);req.onblocked=()=>reject(Error('blocked'));
    req.onsuccess=()=>{
      const database=req.result;
      database.onversionchange=()=>{database.close();db=null;reportDraftError(Error('storage changed'))};
      resolve(database);
    };
  });
}
function readProject(){
  return new Promise((resolve,reject)=>{
    const tx=db.transaction(['project','media'],'readonly'),req=tx.objectStore('project').get(headKey);
    const files=new Map();let meta;
    req.onsuccess=()=>{
      revision=req.result?.rev||null;meta=req.result?.meta;
      knownIds=new Set(meta?.assets.map(a=>a.id)||[]);
      if(!meta)return;
      for(const a of meta.assets){
        const item=tx.objectStore('media').get(a.id);
        item.onsuccess=()=>{
          const data=item.result;
          if(!data||!(data.blob instanceof Blob)||data.blob.size!==a.size)return;
          const file=new File([data.blob],a.name,{type:a.type,lastModified:a.modified});
          fileTags.set(file,a.id);files.set(a.id,{file,thumb:data.thumb,dims:data.dims});
        };
      }
    };
    tx.onabort=()=>reject(tx.error||Error('cannot read'));
    tx.oncomplete=()=>resolve(meta?{meta,files}:null);
  });
}
function commitDraft(data){
  return new Promise((resolve,reject)=>{
    if(!db||conflict){reject(Error('unavailable'));return}
    const rev=makeTag(),ids=new Set(data?.files.keys()||[]);
    let tx;
    try{tx=db.transaction(['project','media'],'readwrite',{durability:'strict'})}
    catch{tx=db.transaction(['project','media'],'readwrite')}
    let failure;
    tx.onabort=()=>reject(failure||tx.error||Error('cannot save'));
    tx.oncomplete=()=>{revision=rev;knownIds=ids;resolve()};
    const heads=tx.objectStore('project'),assets=tx.objectStore('media'),old=heads.get(headKey);
    old.onsuccess=()=>{
      if((old.result?.rev||null)!==revision){
        conflict=true;tx.abort();return;
      }
      try{
        for(const id of knownIds)if(!ids.has(id))assets.delete(id);
        if(data)for(const [id,{file,thumb,dims}] of data.files){
          if(!knownIds.has(id)){
            // Store bytes in the browser, independent of the source file's path.
            assets.put({blob:file.slice(0,file.size,file.type),thumb,dims},id);
          }
        }
        heads.put({rev,meta:data?.meta||null},headKey);
      }catch(err){failure=err;tx.abort()}
    };
  });
}
function markDirty(){
  if(restoring||pausedSave||!projectReady)return;
  dirty=true;
  if(conflict||failedDraft||!db){if(!sessionError)reportDraftError(Error('storage'));return}
  if(!sessionError&&!importing)setDraftState('busy','Menyimpan…');
  if(!savePending){
    savePending=true;
    queueMicrotask(()=>{savePending=false;writeLatest()});
  }
}
async function writeLatest(){
  if(writing||!dirty||restoring||pausedSave||!db||conflict||failedDraft)return;
  if(photos.some(p=>p.decoding))return;
  writing=true;setProjectButtons();
  try{
    while(dirty&&!restoring){
      dirty=false;
      const data=isActiveDraft()?bundle():null;
      await commitDraft(data);
      if(!dirty&&!importing)showSaved(data?.meta);
    }
  }catch(err){dirty=true;reportDraftError(err)}
  finally{writing=false;setProjectButtons()}
}
function savePosition(){
  if(restoring||loading||!photos.length||offline||rec)return;
  needsProgressSave=true;
  if(!positionTimer)positionTimer=setTimeout(checkpointPosition,500);
}
function checkpointPosition(){
  clearTimeout(positionTimer);positionTimer=0;
  if(needsProgressSave&&!offline&&!rec){needsProgressSave=false;markDirty()}
}
function lastChance(){
  if((playing||trial)&&!loading&&!restoring)needsProgressSave=true;
  checkpointPosition();if(dirty)writeLatest();
}
window.addEventListener('pagehide',lastChance);
document.addEventListener('visibilitychange',()=>{if(document.hidden)lastChance()});
window.addEventListener('beforeunload',e=>{
  if(importing||writing||dirty||savePending||(!restoring&&photos.some(p=>p.decoding))){
    e.preventDefault();e.returnValue='';
  }
});

function checkBundle({meta,files}){
  if(!meta||meta.schema!==1||!Array.isArray(meta.assets)||!Array.isArray(meta.items)||!Array.isArray(meta.fonts)||
    !meta.settings||files.size!==meta.assets.length)throw Error('Proyek tidak lengkap');
  for(const a of meta.assets){
    if(typeof a.name!=='string'||typeof a.id!=='string'||!Number.isSafeInteger(a.size)||a.size<0||files.get(a.id)?.file.size!==a.size)throw Error('Berkas tidak tersedia');
  }
  for(const id of [...meta.fonts,...meta.items.map(p=>p.id),...(meta.music?[meta.music]:[])])if(!files.has(id))throw Error('Media tidak lengkap');
  if(meta.items.some(p=>typeof p.video!=='boolean'))throw Error('Format media');
  for(const map of [meta.originalBeats,meta.manualBeats])if(map){
    if(!Number.isFinite(map.step)||map.step<.1||map.step>3||!Number.isFinite(map.bpm)||!Array.isArray(map.beats)
       ||map.beats.some((t,i)=>!Number.isFinite(t)||t<0||i>0&&t<=map.beats[i-1]))throw Error('Beat tidak valid');
  }
}
async function readStill(data){
  if(data.thumb?.startsWith('data:image/jpeg;base64,')&&data.dims?.length===2){
    try{
      const raw=atob(data.thumb.split(',')[1]),bytes=Uint8Array.from(raw,x=>x.charCodeAt(0));
      const im=await createImageBitmap(new Blob([bytes],{type:'image/jpeg'}));
      return {file:data.file,name:data.file.name,dims:data.dims,thumb:data.thumb,im};
    }catch{}
  }
  return photoItem(data.file);
}
function applyItem(item,state){
  if(Number.isFinite(state.customSeconds)&&state.customSeconds>0&&state.customSeconds<=maxSeconds(item))
    item.customSeconds=Math.max(Math.min(.1,item.duration||.1),state.customSeconds);
  if(divisions.some(d=>d.id===state.customBeats))item.customBeats=state.customBeats;
  if(state.durationMode==='beats'&&item.customBeats||state.durationMode==='seconds'&&item.customSeconds)item.durationMode=state.durationMode;
  const choices={
    fit:['whole','fill','default','native'],move:['in','out','off','default'],enter:[...Object.keys(entranceNames),'default'],
    autoMove:['in','out','off'],autoEnter:Object.keys(entranceNames)
  };
  for(const [key,allowed] of Object.entries(choices))if(allowed.includes(state[key]))item[key]=state[key];
  if(Number.isInteger(state.place)&&state.place>=-1&&state.place<=5)item.place=state.place;
  if(Number.isFinite(state.fx))item.fx=clamp(state.fx);
  if(Number.isFinite(state.fy))item.fy=clamp(state.fy);
  if(Number.isFinite(state.zoom))item.zoom=Math.max(.25,Math.min(4,state.zoom));
}
async function readAudio(file){
  ctx??=new AudioContext();return await ctx.decodeAudioData(await file.arrayBuffer());
}
async function stageDraft(data){
  checkBundle(data);
  const {meta,files}=data,items=[],fonts=[];
  let audio=null,backing=meta.music?files.get(meta.music).file:null;
  try{
    if(backing)audio=await readAudio(backing);
    for(const id of meta.fonts){
      const file=files.get(id).file,name='VinaLocal'+(builtinCount+fonts.length);
      const face=await new FontFace(name,await file.arrayBuffer()).load();
      fonts.push({file,name,face});
    }
    let n=0;
    for(const state of meta.items){
      if(n%6===0||n+1===meta.items.length)setDraftState('busy','Membuka media '+(n+1)+' dari '+meta.items.length+'…');
      const stored=files.get(state.id);
      const p=state.video?await videoItem(stored.file,state):await readStill(stored);
      items.push(p);applyItem(p,state);
      if(state.video&&state.useSound===true){p.sound=await readAudio(stored.file);p.useSound=true}
      n++;if(n%15===0)await new Promise(r=>setTimeout(r,0));
    }
    return {meta,items,fonts,backing,audio};
  }catch(err){items.forEach(dispose);throw err}
}
function restorePrefs(pref){
  for(const id of settingIds){
    const el=$(id);
    let v=pref[id]??defaultPrefs[id];
    if(el.type==='checkbox'){el.checked=typeof v==='boolean'?v:defaultPrefs[id];continue}
    if(el.tagName==='SELECT'&&![...el.options].some(opt=>opt.value===v))v=defaultPrefs[id];
    if(el.type==='text')v=String(v).slice(0,el.maxLength);
    if(el.type==='range'&&!Number.isFinite(+v))v=defaultPrefs[id];
    el.value=v;
  }
  $('scaleTxt').textContent=$('stackScale').value+'%';$('powerTxt').textContent=$('power').value+'%';
  $('volText').textContent=$('volume').value+'%';$('offsetLabel').textContent=fmt(+$('offset').value)+' dtk';
  const w=+$('res').value;
  $('c').width=w;$('c').height=w*16/9;$('size').textContent='9 : 16 • '+w+' × '+$('c').height;
}
function installDraft(stage){
  const {meta,items,fonts,backing,audio}=stage;
  stop();trialStop();clearTimeout(positionTimer);positionTimer=0;needsProgressSave=false;
  photos.forEach(dispose);photos=items;wanted.clear();sharpImages.clear();loadQueue=[];currentPhoto=null;
  if(url){URL.revokeObjectURL(url);url=null}
  $('download').hidden=true;$('download').removeAttribute('href');
  for(const f of customFonts)document.fonts.delete(f.face);
  customFonts=fonts;faces.length=builtinCount;$('font').options.length=builtinCount;
  for(const f of fonts){
    document.fonts.add(f.face);faces.push([f.file.name,'',f.name]);$('font').add(new Option(f.file.name,faces.length-1));
  }
  $('fontNote').textContent=fonts.length?'Font dari perangkatmu ikut disimpan dalam proyek.':'Pilih font bawaan atau tambahkan font dari perangkatmu.';
  lastMusicFile=backing;track=audio;taps=[];
  detectedMap=track?meta.originalBeats||null:null;
  beatMap=track?meta.manualBeats||detectedMap:null;
  $('sound').hidden=$('removeAudio').hidden=!track;$('musicNote').hidden=!!track;
  $('audioName').textContent=backing?.name||'Tanpa musik';
  $('offset').max=track?Math.max(0,track.duration-.2):0;
  $('tempo').textContent=beatMap?.manual?'Tempo manual dipulihkan.':'Jika tempo kurang pas, ketuk 4 kali mengikuti lagu.';
  restorePrefs(meta.settings);
  if(!beatMap)$('autoBeat').checked=false;
  refresh();
  const panel=[...$('tabs').children].find(b=>b.dataset.panel===meta.panel)||$('tabs').firstElementChild;
  panel.onclick();
  if(track)waveform();
  pos=Number.isFinite(meta.time)?Math.min(T(),Math.max(0,meta.time)):0;
  draw();if(photos.length)reveal(active());
}
function emptyStage(){
  return {meta:{settings:defaultPrefs,time:0,panel:'effects'},items:[],fonts:[],backing:null,audio:null};
}
async function openLastProject(){
  restoring=true;lock(true);
  let data=null;
  try{
    db=await openStore();data=await readProject();
    if(data){
      installDraft(await stageDraft(data));showSaved(data.meta,true);
    }else showSaved(null);
    dirty=false;
  }catch(err){
    if(data)failedDraft=data;
    else if(db){db.close();db=null}
    reportDraftError(err);
  }finally{
    restoring=false;projectReady=true;lock(false);
  }
}
// A portable archive is a JSON index followed by the original binary files.
// Blobs keep large videos out of base64 strings and out of the JS heap.
const archiveMagic='SUSUN-VINA-1\n';
function exportBackup(){
  if(loading||restoring)return;
  try{
    const data=failedDraft||bundle();checkBundle(data);
    const meta=ascii(JSON.stringify(data.meta));
    const blob=new Blob([ascii(archiveMagic),u32(meta.length),meta,...data.meta.assets.map(a=>data.files.get(a.id).file)],{type:'application/octet-stream'});
    const a=document.createElement('a');a.href=URL.createObjectURL(blob);
    const now=new Date();
    const tag=[now.getFullYear(),now.getMonth()+1,now.getDate(),now.getHours(),now.getMinutes()].map(x=>String(x).padStart(2,'0')).join('-');
    a.download='Recap-Vina-'+tag+'.recap';a.click();window.Salinan?.exported();setTimeout(()=>URL.revokeObjectURL(a.href),300000);
    $('backupInfo').textContent='Cadangan '+sizeOfDraft(blob.size)+' siap diunduh. Gunakan Buka cadangan untuk melanjutkan proyek dari file .recap.';
  }catch{window.Salinan?.warning('Media belum siap. Tunggu hingga proses selesai.');$('backupInfo').textContent='Cadangan belum lengkap. Pastikan semua media dapat dibaca.'}
}
async function parseBackup(file){
  const prefix=archiveMagic.length+4;
  if(file.size<=prefix)throw Error('Format cadangan');
  const bytes=await file.slice(0,prefix).arrayBuffer();
  if(new TextDecoder().decode(bytes.slice(0,archiveMagic.length))!==archiveMagic)throw Error('Format cadangan');
  const len=new DataView(bytes).getUint32(archiveMagic.length);
  if(len>32*1024*1024||prefix+len>file.size)throw Error('Indeks tidak tersedia');
  const meta=JSON.parse(await file.slice(prefix,prefix+len).text());
  if(!Array.isArray(meta.assets))throw Error('Bagian tidak tersedia');
  const files=new Map();let cursor=prefix+len;
  for(const a of meta.assets){
    if(!Number.isSafeInteger(a.size)||a.size<0||cursor+a.size>file.size)throw Error('Isi tidak lengkap');
    const chunk=new File([file.slice(cursor,cursor+a.size)],a.name,{type:a.type,lastModified:a.modified});
    files.set(a.id,{file:chunk});cursor+=a.size;
  }
  if(cursor!==file.size)throw Error('Ukuran cadangan');
  const data={meta,files};checkBundle(data);return data;
}
function toggleProject(open){
  $('projectBody').hidden=!open;$('projectMenu').setAttribute('aria-expanded',String(open));
  setProjectButtons();
}
$('projectMenu').onclick=()=>toggleProject($('projectBody').hidden);
$('backupDraft').onclick=exportBackup;
$('loadBackup').onclick=()=>$('projectFile').click();
$('projectFile').onchange=async e=>{
  const file=e.target.files[0];e.target.value='';
  if(!file||loading||restoring||conflict||writing)return;
  if((failedDraft||isActiveDraft())&&!confirm('Ganti proyek saat ini dengan cadangan? Simpan cadangan proyek saat ini dulu jika masih dibutuhkan.'))return;
  stop();restoring=true;lock(true);let success=false;
  const mode=$('draftLight').dataset.mode,old=$('draftMessage').textContent,note=$('draftNotice').textContent;
  setDraftState('busy','Membaca cadangan…');
  try{
    const next=await stageDraft(await parseBackup(file));
    installDraft(next);failedDraft=null;success=true;window.Salinan?.restored();
    $('status').textContent='Cadangan dibuka. Kamu bisa melanjutkan editan.';
    $('backupInfo').textContent='Cadangan dipulihkan dari '+file.name+'.';
  }catch(err){
    setDraftState(mode,old,note);
    $('backupInfo').textContent='Cadangan tidak bisa dibuka. Pilih file .recap yang lengkap. Proyek saat ini tetap dipertahankan.';
  }finally{restoring=false;lock(false);if(success)markDirty()}
};
$('saveNow').onclick=async()=>{
  if(loading||restoring||conflict||failedDraft)return;
  if(!db){
    try{
      db=await openStore();
      const other=await readProject();
      if(other){conflict=true;reportDraftError(Error('existing'));return}
    }catch(err){reportDraftError(err);return}
  }
  sessionError=false;markDirty();
};
$('resetProject').onclick=async()=>{
  if(loading||writing||conflict||restoring)return;
  if(!confirm('Mulai proyek baru? Foto, video, musik, dan semua pengaturan proyek ini akan dihapus dari simpanan browser. File asli dan cadangan di perangkatmu tetap ada.'))return;
  stop();restoring=true;lock(true);
  try{
    if(db)await commitDraft(null);
    installDraft(emptyStage());failedDraft=null;dirty=false;
    if(db)showSaved(null);else reportDraftError(Error('unavailable'));
    $('backupInfo').textContent='Proyek baru siap. Cadangan .recap yang sudah diunduh tetap bisa dibuka.';
  }catch(err){reportDraftError(err)}
  finally{restoring=false;lock(false)}
};

refresh();openLastProject();

function switchMobile(preview){
  document.querySelector('article').classList.toggle('showPreview',preview);
  $('previewTab').setAttribute('aria-pressed',String(preview));
  $('editorTab').setAttribute('aria-pressed',String(!preview));
  if(preview&&!loading)draw();
  if($('mobileTabs').getBoundingClientRect().top<0)$('mobileTabs').scrollIntoView({block:'start'});
}
$('editorTab').onclick=()=>switchMobile(false);
$('previewTab').onclick=()=>switchMobile(true);

// Detail tools share one selected item and a single timeline.
const cropSurface=$('cropSurface'),cropCanvas=$('cropCanvas'),orderGrid=$('orderGrid');
const touches=new Map();
let gesture=null,toolMode='edit',orderDrag=null,orderFrame=0,pendingCrop=0;
function endTools(){
  endCropGesture();flushCrop();cancelOrderDrag();
  finishOrder();toolMode='edit';
}
function showTool(mode){
  if(!edited||replaceRequest)return;
  trialStop();endCropGesture();flushCrop();cancelOrderDrag();
  if(mode!=='order'&&toolMode==='order'){
    const focus=pickedItems()[0];
    if(focus&&focus!==edited)focusPhoto(focus);
    finishOrder();
  }
  toolMode=mode;
  $('focusBox').classList.toggle('ordering',mode==='order');
  for(const [id,kind] of [['editBasic','edit'],['editCrop','crop'],['editOrder','order']]){
    const tab=$(id);
    tab.setAttribute('aria-pressed',String(mode===kind));
    $(tab.getAttribute('aria-controls')).hidden=mode!==kind;
  }
  $('focusBox').scrollTop=0;
  if(mode==='order'){
    if(!cursorItem)cursorItem=edited;
    buildOrder();showOrder();sizeGrid();showCursor();
  }else if(mode==='crop'){
    paintCropPreview();
  }else if($('focusBox').open){syncEditor();draw()}
}

$('editCrop').onclick=()=>showTool('crop');
$('editOrder').onclick=()=>showTool('order');
$('cropPreview').onclick=()=>showTool('edit');
$('arrange').onclick=()=>{
  if(loading||!photos.length)return;
  focusPhoto(photos[active()]);showTool('order');
};

function cropShot(){return shots[photos.indexOf(edited)]}
function cropImage(s){
  const p=s.p;
  return p.v?(p.v.readyState>=2&&!p.v.seeking?p.v:p.im):(p.hq||p.im);
}
function paintCropPreview(){
  if(toolMode!=='crop'||!edited)return;
  const s=cropShot();if(!s)return;
  const img=cropImage(s),stage=$('cropStage'),scale=cropScale(s);
  const fit=Math.min((stage.clientWidth-26)/s.W,(stage.clientHeight-26)/s.H);
  if(fit<=0)return;
  const w=Math.max(1,Math.round(s.W*fit)),h=Math.max(1,Math.round(s.H*fit));
  cropSurface.style.width=w+'px';cropSurface.style.height=h+'px';
  const density=Math.min(3,Math.max(2,window.devicePixelRatio||1));
  const cw=Math.round(w*density),ch=Math.round(h*density);
  if(cropCanvas.width!==cw||cropCanvas.height!==ch){cropCanvas.width=cw;cropCanvas.height=ch}
  const b=cropCanvas.getContext('2d');
  b.setTransform(cw/s.W,0,0,ch/s.H,cw/2,ch/2);b.clearRect(-s.W/2,-s.H/2,s.W,s.H);
  b.imageSmoothingQuality='high';
  if(framing(s))paintCrop(b,img,s.W,s.H,s.p,scale);
  else b.drawImage(img,-s.W/2,-s.H/2,s.W,s.H);
  const pct=Math.round(scale*100);
  $('zoom').value=pct;$('zTxt').textContent=pct+'%';
  $('grow').disabled=pct>=400;$('shrink').disabled=pct<=25;
  const geo=cropGeometry(img,s.W,s.H,s.p,scale);
  $('cropNote').textContent=scale<1?'Ruang kosong diisi latar buram.':
    geo.extentX+geo.extentY<1?'Perbesar gambar agar bisa digeser.':'Garis bantu tidak ikut dalam video.';
  $('cropFit').setAttribute('aria-pressed',String(s.whole&&pct===100));
  $('cropFill').setAttribute('aria-pressed',String(!s.whole&&pct===100));
}
new ResizeObserver(paintCropPreview).observe($('cropStage'));
function flushCrop(){
  if(!pendingCrop)return;
  clearTimeout(pendingCrop);pendingCrop=0;
  invalidate();updateTimeBadges();
}
function setFraming(z,dx=0,dy=0,pivotX=0,pivotY=0){
  if(!edited||toolMode!=='crop')return;
  const s=cropShot(),p=s.p,im=cropImage(s);
  const old=cropScale(s),zoom=Math.max(.25,Math.min(4,Math.round(z*100)/100));
  const cur=cropGeometry(im,s.W,s.H,p,old);
  const next=cropGeometry(im,s.W,s.H,p,zoom);
  const shift=(center,anchor,delta,limit)=>Math.max(-limit,Math.min(limit,anchor+(center-anchor)*zoom/old+delta));
  const x=shift(cur.x,pivotX,dx,next.extentX),y=shift(cur.y,pivotY,dy,next.extentY);
  if(old===zoom&&Math.abs(cur.x-x)<.0001&&Math.abs(cur.y-y)<.0001)return;
  p.fit=s.whole?'native':'fill';p.zoom=zoom;
  p.fx=.5-x/next.width;p.fy=.5-y/next.height;
  // Avoid rebuilding hundreds of thumbnails and writing a draft for every pointer event.
  paintCropPreview();draw();
  clearTimeout(pendingCrop);pendingCrop=setTimeout(flushCrop,180);
}
function cropPreset(fit){
  if(!edited)return;
  endCropGesture();flushCrop();
  revisePhoto({fit,zoom:1,fx:.5,fy:.5});paintCropPreview();
}
$('cropFit').onclick=()=>cropPreset('whole');
$('cropFill').onclick=()=>cropPreset('fill');
$('cropReset').onclick=()=>cropPreset('default');
$('cropCenter').onclick=()=>{if(edited){revisePhoto({fx:.5,fy:.5});paintCropPreview()}};
$('zoom').oninput=()=>setFraming(+$('zoom').value/100);
$('zoom').onchange=flushCrop;
$('shrink').onclick=()=>setFraming(cropScale(cropShot())-.1);
$('grow').onclick=()=>setFraming(cropScale(cropShot())+.1);
function cropPoint(e){
  const r=cropSurface.getBoundingClientRect(),s=cropShot();
  return {x:((e.clientX-r.left)/r.width-.5)*s.W,y:((e.clientY-r.top)/r.height-.5)*s.H};
}
function fingers(){
  const [a,b]=touches.values();
  if(!b)return a;
  return {x:(a.x+b.x)/2,y:(a.y+b.y)/2,dist:Math.hypot(a.x-b.x,a.y-b.y)};
}
function endCropGesture(){
  touches.clear();gesture=null;cropSurface.classList.remove('dragging');
}
cropSurface.onpointerdown=e=>{
  if(!edited||e.button!==0||touches.size>=2)return;
  e.preventDefault();cropSurface.focus({preventScroll:true});
  cropSurface.setPointerCapture(e.pointerId);touches.set(e.pointerId,cropPoint(e));
  gesture=fingers();cropSurface.classList.add('dragging');
};
cropSurface.onpointermove=e=>{
  if(!touches.has(e.pointerId))return;
  touches.set(e.pointerId,cropPoint(e));
  const cur=fingers(),prev=gesture;
  const change=prev.dist>1&&cur.dist>1?cur.dist/prev.dist:1;
  // Preserve tiny pinch increments even when the displayed zoom rounds to 1%.
  const z=cropScale(cropShot());
  cur.exact=Math.max(.25,Math.min(4,(prev.exact??z)*change));
  setFraming(cur.exact,cur.x-prev.x,cur.y-prev.y,prev.x,prev.y);
  gesture=cur;
};
cropSurface.onpointerup=cropSurface.onpointercancel=cropSurface.onlostpointercapture=e=>{
  if(!touches.delete(e.pointerId))return;
  if(touches.size)gesture=fingers();
  else{endCropGesture();flushCrop()}
};
cropSurface.addEventListener('wheel',e=>{
  if(!edited||e.ctrlKey||toolMode!=='crop')return;
  e.preventDefault();const anchor=cropPoint(e);
  setFraming(cropScale(cropShot())-Math.sign(e.deltaY)*.1,0,0,anchor.x,anchor.y);
},{passive:false});
cropSurface.onkeydown=e=>{
  const a={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[e.key];
  if(!a&&!['+','=','-'].includes(e.key))return;
  e.preventDefault();const z=cropScale(cropShot()),k=e.shiftKey?28:6;
  if(a)setFraming(z,a[0]*k,a[1]*k);
  else setFraming(z+(e.key==='-'?-.1:.1));
};
window.addEventListener('pagehide',flushCrop);
document.addEventListener('visibilitychange',()=>{if(document.hidden)flushCrop()});


function buildOrder(){
  const items=document.createDocumentFragment();
  photos.forEach((p,i)=>{
    const tile=document.createElement('button');
    tile.className='orderTile';tile.dataset.position=i;tile.tabIndex=-1;
    tile.setAttribute('aria-label',(p.v?'Video ':'Foto ')+(i+1)+' · '+p.name);
    tile.title=p.name;
    const img=new Image();img.alt='';img.draggable=false;img.src=p.thumb;
    const num=document.createElement('span');num.textContent=(p.v?'▶ ':'')+(i+1);
    const grip=document.createElement('i');grip.setAttribute('aria-hidden','true');
    grip.textContent='⠿';
    const check=document.createElement('b');check.className='orderCheck';
    check.setAttribute('aria-hidden','true');check.textContent='✓';
    tile.append(img,num,grip,check);
    const summary=info(shots[i]);tile.title=p.name+' · '+summary;
    if(adjusted(p)){
      const tag=document.createElement('small');
      tag.className='orderTime';tag.textContent=p.durationMode==='beats'?pulse(p.customBeats).label+' ♫':shortNumber(p.slot)+'s';
      tile.append(tag);
    }
    items.append(tile);
  });
  orderGrid.replaceChildren(items);
}
// Selections follow media objects. Photos with identical filenames stay distinct.
let multiOrder=false,rangeAnchor=null;
const picked=new Set(),orderHistory=[];
function pickedItems(){
  return multiOrder?photos.filter(p=>picked.has(p)):edited?[edited]:[];
}
function setPicked(items=[]){
  picked.clear();
  for(const item of items)picked.add(item);
  rangeAnchor=items.at(-1)||null;
}
function finishOrder(){
  for(const entry of orderHistory)entry.removed.forEach(dispose);
  orderHistory.length=0;resetDesk();
  multiOrder=false;setPicked();orderGrid.replaceChildren();
  $('focusBox').classList.remove('ordering');
  $('editBasic').disabled=$('editCrop').disabled=false;
  $('movingThumb').removeAttribute('src');
}
function rememberOrder(removed=[]){
  // Retain removed objects only for undo in this open editor. Autosave excludes them.
  orderFuture.length=0;orderHistory.push(historyEntry(removed));
  if(orderHistory.length>20)orderHistory.shift().removed.forEach(dispose);
}
function showOrder(message='',revealSelected=true){
  const items=pickedItems(),n=items.length,total=photos.length,first=photos.indexOf(items[0]);
  const lastIndex=photos.indexOf(items.at(-1)),single=n===1;
  const canMove=n>0&&n<total;
  const compact=n>0&&lastIndex-first+1===n;
  $('orderDesk').classList.toggle('multi',multiOrder);
  $('editBasic').disabled=$('editCrop').disabled=!total;
  $('photoTitle').textContent=!total?'Album kosong':multiOrder?n+' dipilih dari '+total:
    (edited.v?'Video ':'Foto ')+(first+1)+' dari '+total;
  $('groupEdit').hidden=!multiOrder||!total;
  $('groupEdit').disabled=!n;
  $('groupEdit').lastElementChild.textContent='Durasi & efek'+(n?' ('+n+')':'');
  $('selectionTools').hidden=$('moveGroup').hidden=orderGrid.hidden=$('orderTip').hidden=!total;
  $('selectGroup').setAttribute('aria-pressed',String(multiOrder));
  $('selectGroup').lastElementChild.textContent=multiOrder?'Batal pilih':'Pilih beberapa';
  $('selectGroup').disabled=total<2&&!multiOrder;
  $('selectEvery').hidden=!multiOrder;
  $('selectEvery').textContent=n===total?'Lepas semua':'Pilih semua';
  $('deleteOrder').disabled=n===0;
  $('deleteOrder').lastElementChild.textContent=multiOrder?'Hapus'+(n?' ('+n+')':''):(edited?.v?'Hapus video':'Hapus foto');
  if(n)$('movingThumb').src=items[0].thumb;
  $('movingThumb').style.visibility=n?'visible':'hidden';
  $('moveToText').textContent=multiOrder?'Mulai di nomor':'Pindah ke nomor';
  $('moveNumber').max=total;$('moveNumber').value=n?first+1:'';
  $('moveMedia').disabled=$('moveNumber').disabled=!canMove;
  $('goFirst').disabled=$('goLeft').disabled=!canMove||(compact&&first===0);
  $('goRight').disabled=$('goLast').disabled=!canMove||(compact&&lastIndex===total-1);
  $('orderMessage').textContent=message||(!n?'Ketuk foto atau video yang ingin dipilih.':
    n===total?total>1?'Semua media dipilih.':'Tersisa satu media.':
    single?'Pilih gambar, lalu tentukan nomor tujuan.':'Pilihan akan dipindah berurutan mulai dari nomor tujuan.');
  for(const b of orderGrid.children){
    const p=photos[+b.dataset.position],on=multiOrder?picked.has(p):p===edited;
    if(b.getAttribute('aria-pressed')!==String(on))b.setAttribute('aria-pressed',String(on));
    const pasteTarget=pendingMove?.target===p&&!on;
    b.classList.toggle('pasteHere',pasteTarget);
    if(pasteTarget)b.dataset.dest=$('pasteSide').value==='after'?'Sesudah':'Sebelum';
  }
  orderInfo(n,total);
  const tile=orderGrid.children[first];
  if(revealSelected&&tile){
    const r=tile.getBoundingClientRect(),bounds=orderGrid.getBoundingClientRect();
    if(r.top<bounds.top+4||r.bottom>bounds.bottom-4)
      orderGrid.scrollTop+=r.top-bounds.top-(bounds.height-r.height)/2;
  }
}
function redrawOrder(focus,message,top=orderGrid.scrollTop,revealSelected=true,restoringOrder=false){
  rangeBase=null;
  if(!restoringOrder){cursorItem=rangeAnchor=focus||null;explicitPick=true}
  stop();trialStop();drag=null;
  if(!focus){clearReplace();edited=null}
  refresh();
  if(focus)focusPhoto(focus);
  buildOrder();orderGrid.scrollTop=top;
  showOrder(message,revealSelected);
  showCursor(revealSelected);
}
function rearrange(list,items,to){
  const chosen=new Set(items);
  const rest=list.filter(p=>!chosen.has(p));
  const start=Math.min(to,rest.length);
  const block=list.filter(p=>chosen.has(p));
  return {start,list:rest.slice(0,start).concat(block,rest.slice(start))};
}
// Main thumbnail strip remains draggable without opening the order editor.
function moveItem(from,to){
  if(loading||from==null||!photos[from]||!photos[to]||from===to)return;
  photos=rearrange(photos,[photos[from]],to).list;drag=null;
  refresh();pos=at(to)+(at(to+1)-at(to))*.61;draw();reveal(to);savePosition();
}
function moveOrder(items,to){
  if(loading||replaceRequest||!items.length||!Number.isInteger(to)||to<0||to>=photos.length)return;
  const next=rearrange(photos,items,to);
  if(!next.list.some((p,i)=>p!==photos[i])){showOrder('Urutan sudah sesuai.',false);return}
  rememberOrder();
  const first=photos.indexOf(items[0]),n=items.length;
  photos=next.list;
  const message=n===1?(items[0].v?'Video':'Foto')+' '+(first+1)+' dipindah ke '+(next.start+1)+'.':
    n+' media dipindah ke nomor '+(next.start+1)+'–'+(next.start+n)+'.';
  redrawOrder(items[0],message);
}
$('moveMedia').onclick=()=>{
  const target=$('moveNumber').valueAsNumber;
  if(!Number.isInteger(target)||target<1||target>photos.length){
    $('orderMessage').textContent='Masukkan nomor 1 sampai '+photos.length+'.';
    $('moveNumber').focus();$('moveNumber').select();return;
  }
  moveOrder(pickedItems(),target-1);
};
$('moveNumber').onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();e.target.blur();$('moveMedia').click()}};
$('moveNumber').onfocus=e=>e.target.select();
$('goFirst').onclick=()=>moveOrder(pickedItems(),0);
$('goLast').onclick=()=>moveOrder(pickedItems(),photos.length-1);
$('goLeft').onclick=()=>{
  const items=pickedItems();moveOrder(items,Math.max(0,photos.indexOf(items[0])-1));
};
$('goRight').onclick=()=>{
  const items=pickedItems();moveOrder(items,Math.min(photos.length-items.length,photos.indexOf(items.at(-1))+2-items.length));
};
// All edits stay local to the order dialog. Cut is a pending move, not a deletion.
let cursorItem=null,rangeBase=null,pendingMove=null,explicitPick=false;
const orderFuture=[];
let tileSize=matchMedia('(max-width:600px)').matches?1:2;
function resetDesk(){
  orderFuture.length=0;pendingMove=null;rangeBase=null;cursorItem=null;explicitPick=false;
  $('orderDesk').classList.remove('cutting');
}
function currentIndex(){
  const at=photos.indexOf(cursorItem);
  return at>=0?at:Math.max(0,photos.indexOf(edited));
}
function gridColumns(){
  const row=orderGrid.firstElementChild;
  if(!row)return 1;
  let cols=0;
  for(const b of orderGrid.children){
    if(b.offsetTop!==row.offsetTop)break;
    cols++;
  }
  return Math.max(1,cols);
}
function showCursor(scroll=true,focus=true){
  const i=currentIndex(),tile=orderGrid.children[i];
  if(!tile)return;
  const old=orderGrid.querySelector('.cursorTile');
  if(old!==tile){
    if(old){old.classList.remove('cursorTile');old.tabIndex=-1}
    tile.classList.add('cursorTile');tile.tabIndex=0;
  }
  if(focus)tile.focus({preventScroll:true});
  if(scroll){
    const r=tile.getBoundingClientRect(),g=orderGrid.getBoundingClientRect();
    if(r.top<g.top+7)orderGrid.scrollTop+=r.top-g.top-9;
    else if(r.bottom>g.bottom-7)orderGrid.scrollTop+=r.bottom-g.bottom+9;
  }
}
function sizeGrid(delta=0){
  const max=matchMedia('(max-width:600px)').matches?3:4;
  tileSize=Math.max(0,Math.min(max,Math.min(max,tileSize)+delta));
  orderGrid.style.setProperty('--tileMin',[78,92,114,146,186][tileSize]+'px');
  orderGrid.style.setProperty('--perRow',[4,3,2,1][tileSize]);
  $('smallGrid').disabled=tileSize===0;$('largeGrid').disabled=tileSize===max;
  showCursor(true,false);
}
window.addEventListener('resize',()=>{if(toolMode==='order')sizeGrid()});
$('smallGrid').onclick=()=>sizeGrid(-1);
$('largeGrid').onclick=()=>sizeGrid(1);
function orderInfo(n,total){
  const busy=!!pendingMove;
  $('orderDesk').classList.toggle('cutting',busy);
  $('pasteBar').hidden=!busy;
  $('selectionTools').hidden=$('moveGroup').hidden=!total||busy;
  $('cutGroup').disabled=!n||n===total;
  $('undoOrder').disabled=!orderHistory.length&&!busy;
  $('redoOrder').disabled=!orderFuture.length||busy;
  $('editBasic').disabled=$('editCrop').disabled=!total||busy;
  $('orderTip').textContent=busy?'Pilih gambar tujuan, lalu tekan Tempel. Urutan belum berubah.':
    matchMedia('(pointer:fine)').matches?'Ctrl + klik untuk memilih terpisah. Shift + klik atau Shift + panah untuk memilih rentang. Ctrl + X untuk potong, Ctrl + V untuk tempel, Ctrl + Z untuk urungkan.':
    'Ketuk Pilih beberapa, lalu Potong. Pilih tujuan dan ketuk Tempel. Kamu juga bisa menyeret tanda ⠿.';
  if(busy){
    const {items,target}=pendingMove;
    const idx=photos.indexOf(target);
    $('pastePoint').textContent=idx<0?'Pilih tujuan':'No. '+(idx+1);
    $('pasteGroup').disabled=idx<0||items.includes(target);
    $('orderMessage').textContent=idx<0?items.length+' media siap dipindah. Pilih foto atau video tujuan.':
      items.includes(target)?'Pilih tujuan di luar kelompok yang dipotong.':
      items.length+' media akan ditempel '+($('pasteSide').value==='after'?'sesudah':'sebelum')+' nomor '+(idx+1)+'.';
  }
  showCursor(false,false);
}
function beginCut(){
  const items=pickedItems();
  if(pendingMove||!items.length||items.length===photos.length||loading)return;
  cancelOrderDrag();rangeBase=null;
  pendingMove={items,target:null,origin:cursorItem||items[0]};
  $('pasteSide').value='before';
  showOrder('',false);showCursor();
}
function dropCut(){
  if(!pendingMove)return;
  cursorItem=pendingMove.origin;pendingMove=null;
  showOrder('Pemindahan dibatalkan.',false);showCursor();
}
function pointAt(i){
  if(!pendingMove||!photos[i])return;
  pendingMove.target=cursorItem=photos[i];showOrder('',false);showCursor();
}
function pasteSelection(end=false){
  if(!pendingMove)return;
  const {items,target}=pendingMove,chosen=new Set(items);
  const rest=photos.filter(p=>!chosen.has(p));
  if(!end&&!rest.includes(target)){
    $('orderMessage').textContent='Klik gambar tujuan di luar pilihan dulu.';return;
  }
  const to=end?rest.length:rest.indexOf(target)+Number($('pasteSide').value==='after');
  cursorItem=pendingMove.origin;pendingMove=null;
  moveOrder(items,to);showCursor();
}
$('cutGroup').onclick=beginCut;
$('stopCut').onclick=dropCut;
$('pasteSide').onchange=()=>showOrder('',false);
$('pasteGroup').onclick=()=>pasteSelection();
$('pasteEnd').onclick=()=>pasteSelection(true);
function historyEntry(removed=[]){
  return {list:photos.slice(),focus:edited,multi:multiOrder,selection:[...picked],top:orderGrid.scrollTop,
    removed,cursor:cursorItem,anchor:rangeAnchor,explicitPick};
}
function stepHistory(redo=false){
  if(loading||replaceRequest)return;
  if(pendingMove){dropCut();return}
  const src=redo?orderFuture:orderHistory,dest=redo?orderHistory:orderFuture;
  if(!src.length)return;
  const entry=src.pop(),now=historyEntry(entry.removed);
  if(entry.edits){
    now.edits=entry.edits.map(({item})=>({item,values:batchFields.map(key=>item[key])}));
    restoreBatch(entry.edits);
  }
  dest.push(now);
  photos=entry.list;multiOrder=entry.multi;setPicked(entry.selection);
  cursorItem=entry.cursor;rangeAnchor=entry.anchor;rangeBase=null;explicitPick=entry.explicitPick;
  const note=redo?'Perubahan diterapkan kembali.':entry.edits?'Durasi dan efek dikembalikan.':entry.removed.length?'Media dikembalikan.':'Urutan dikembalikan.';
  redrawOrder(entry.focus,note,entry.top,false,true);
  if(photos.length)showCursor(false);
}
$('undoOrder').onclick=()=>stepHistory();
$('redoOrder').onclick=()=>stepHistory(true);
$('selectGroup').onclick=()=>{
  multiOrder=!multiOrder;setPicked();rangeBase=null;cursorItem=edited;explicitPick=false;
  if(!multiOrder&&edited)focusPhoto(edited);
  showOrder('',!multiOrder);showCursor();
};
function selectAllItems(clear){
  if(!photos.length||pendingMove)return;
  multiOrder=true;rangeBase=null;setPicked(clear?[]:photos);
  rangeAnchor=cursorItem||edited;showOrder('',false);showCursor(false);
}
$('selectEvery').onclick=()=>selectAllItems(picked.size===photos.length);
function extendRange(index,additive){
  let start=photos.indexOf(rangeAnchor);
  if(start<0){start=currentIndex();rangeAnchor=photos[start]}
  if(rangeBase===null)rangeBase=additive?new Set(pickedItems()):new Set();
  multiOrder=true;picked.clear();
  for(const p of rangeBase)picked.add(p);
  for(let j=Math.min(start,index);j<=Math.max(start,index);j++)picked.add(photos[j]);
}
function selectTile(i,e={}){
  const p=photos[i];
  if(!p||toolMode!=='order')return;
  if(pendingMove){pointAt(i);return}
  const ctrl=e.ctrlKey||e.metaKey;
  if(e.shiftKey){
    extendRange(i,!!ctrl);
  }else{
    rangeBase=null;
    if(ctrl&&!multiOrder){setPicked(explicitPick?[edited]:[]);multiOrder=true}
    if(multiOrder){
      if(picked.has(p))picked.delete(p);else picked.add(p);
    }else focusPhoto(p);
    rangeAnchor=p;
  }
  cursorItem=p;explicitPick=true;
  showOrder(multiOrder?'':'Nomor '+(i+1)+' dipilih.',false);showCursor();
}
orderGrid.onclick=e=>{
  const tile=e.target.closest('.orderTile');
  if(tile&&!orderDrag)selectTile(+tile.dataset.position,e);
};
function navigateGrid(key,shift,ctrl){
  const i=currentIndex(),cols=gridColumns(),last=photos.length-1;
  if(last<0)return;
  let target=({ArrowLeft:i-1,ArrowRight:i+1,ArrowUp:i<cols?i:i-cols,
    ArrowDown:Math.floor(i/cols)===Math.floor(last/cols)?i:i+cols,Home:0,End:last})[key];
  target=Math.min(last,Math.max(0,target));
  if(pendingMove){pointAt(target);return}
  if(shift){selectTile(target,{ctrlKey:ctrl,shiftKey:true});return}
  if(ctrl||multiOrder){
    cursorItem=photos[target];rangeAnchor=cursorItem;rangeBase=null;
    showCursor();$('orderMessage').textContent='Nomor '+(target+1)+' aktif. Tekan spasi untuk mengubah pilihan.';
    return;
  }
  selectTile(target);
}
// Keep the browser's shortcuts intact in text fields and nested dialogs.
$('focusBox').addEventListener('keydown',e=>{
  if(toolMode!=='order'||e.defaultPrevented||e.altKey||e.isComposing||batchBox.open||$('deleteCheck').open||loading)return;
  const ctrl=e.ctrlKey||e.metaKey,key=e.key.toLowerCase();
  if(e.key==='Escape'&&pendingMove){e.preventDefault();dropCut();return}
  if(e.target.closest('input,textarea,[contenteditable=true]')||e.target.closest('select')&&!ctrl)return;
  const swallow=()=>{e.preventDefault();e.stopPropagation()};
  if(orderDrag)return;
  if(ctrl&&['x','v','z','y','a'].includes(key)){
    swallow();if(e.repeat)return;
    if(key==='z'||key==='y')stepHistory(key==='y'||e.shiftKey);
    else if(key==='x')beginCut();
    else if(key==='v')pasteSelection();
    else if(key==='a')selectAllItems(false);
  }else if(['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','Home','End'].includes(e.key)){
    swallow();navigateGrid(e.key,e.shiftKey,ctrl);
  }else if(!e.repeat&&key==='delete'&&!pendingMove){
    swallow();$('deleteOrder').click();
  }else if(key===' '&&orderGrid.contains(e.target)&&!pendingMove){
    swallow();if(!e.repeat)selectTile(currentIndex(),{ctrlKey:!multiOrder});
  }else if(key==='enter'&&pendingMove&&orderGrid.contains(e.target)){
    swallow();if(!e.repeat)pasteSelection();
  }
});
orderGrid.addEventListener('focusin',e=>{
  const t=e.target.closest('.orderTile');
  if(t&&photos[+t.dataset.position])cursorItem=photos[+t.dataset.position];
});

// Also support the browser's cut/paste commands without reading external clipboard data.
for(const command of ['cut','paste']){
  $('focusBox').addEventListener(command,e=>{
    if(toolMode!=='order'||loading||e.defaultPrevented||batchBox.open||$('deleteCheck').open||
      e.target.closest('input,textarea,[contenteditable=true]')||orderDrag)return;
    if(command==='paste'&&!pendingMove)return;
    e.preventDefault();
    if(command==='cut')beginCut();else pasteSelection();
  });
}
function removeFromOrder(items){
  if(loading||replaceRequest||!items.length||toolMode!=='order')return;
  const first=photos.indexOf(items[0]),removing=new Set(items);
  rememberOrder(items);
  photos=photos.filter(p=>!removing.has(p));
  multiOrder=false;setPicked();
  const label=items.length===1?(items[0].v?'Video':'Foto'):items.length+' media';
  redrawOrder(photos[Math.min(first,photos.length-1)],label+' dihapus dari proyek.');
  if(!photos.length)$('undoOrder').focus({preventScroll:true});
}
$('deleteOrder').onclick=()=>{
  const items=pickedItems();
  if(!items.length||loading||replaceRequest)return;
  if(items.length===1&&photos.length>1){removeFromOrder(items);return}
  const videos=items.filter(p=>p.v).length;
  const label=[items.length>videos?(items.length-videos)+' foto':'',videos?videos+' video':''].filter(Boolean).join(' dan ');
  $('deleteQuestion').textContent='Hapus '+label+' dari proyek?';
  $('deleteYes').textContent='Hapus ('+items.length+')';
  $('deleteCheck').showModal();
};
$('deleteCancel').onclick=()=>$('deleteCheck').close();
$('deleteYes').onclick=()=>{
  if(!$('deleteCheck').open)return;
  $('deleteCheck').close();removeFromOrder(pickedItems());
};

function cancelOrderDrag(){
  cancelAnimationFrame(orderFrame);orderFrame=0;
  if(!orderDrag)return;
  const d=orderDrag;orderDrag=null;
  d.ghost?.remove();d.target?.classList.remove('dropHere');
  d.tile.classList.remove('lifted');
  if(orderGrid.hasPointerCapture(d.id))orderGrid.releasePointerCapture(d.id);
}
function findDestination(d){
  let tile=document.elementFromPoint(d.x,d.y)?.closest('.orderTile');
  if(tile&&!orderGrid.contains(tile))tile=null;
  if(tile===d.target)return;
  d.target?.classList.remove('dropHere');d.target=tile;
  if(tile){
    tile.classList.add('dropHere');
    const at=+tile.dataset.position;
    const start=Math.min(at,photos.length-d.items.length);
    $('orderMessage').textContent=d.items.includes(photos[at])?'Lepaskan di gambar lain.':
      d.items.length===1?'Pindah dari '+(d.from+1)+' ke '+(at+1):
        'Pindah ke nomor '+(start+1)+'–'+(start+d.items.length)+'.';
  }else $('orderMessage').textContent='Lepaskan di atas gambar tujuan.';
}
function scrollOrder(){
  if(!orderDrag?.ghost)return;
  const d=orderDrag,r=orderGrid.getBoundingClientRect();
  if(d.x>=r.left&&d.x<=r.right&&d.y>r.top-20&&d.y<r.bottom+20){
    const dy=d.y<r.top+32?-8:d.y>r.bottom-32?8:0;
    if(dy){orderGrid.scrollTop+=dy;findDestination(d)}
  }
  orderFrame=requestAnimationFrame(scrollOrder);
}
orderGrid.onpointerdown=e=>{
  const tile=e.target.closest('.orderTile');
  if(!tile||orderDrag||pendingMove||e.button!==0||(e.pointerType!=='mouse'&&e.target.tagName!=='I'))return;
  e.preventDefault();
  const from=+tile.dataset.position,items=multiOrder?pickedItems():[photos[from]];
  orderDrag={tile,id:e.pointerId,from,items,x0:e.clientX,y0:e.clientY,canDrag:items.includes(photos[from])};
  orderGrid.setPointerCapture(e.pointerId);
};
orderGrid.onpointermove=e=>{
  const d=orderDrag;
  if(!d||d.id!==e.pointerId||!d.canDrag)return;
  d.x=e.clientX;d.y=e.clientY;
  if(!d.ghost){
    if(Math.hypot(d.x-d.x0,d.y-d.y0)<5)return;
    d.ghost=document.createElement('div');d.ghost.className='orderGhost';
    d.ghost.setAttribute('aria-hidden','true');d.ghost.append(d.tile.firstChild.cloneNode());
    if(d.items.length>1){
      const count=document.createElement('b');count.textContent=d.items.length;d.ghost.append(count);
    }
    $('focusBox').append(d.ghost);d.tile.classList.add('lifted');scrollOrder();
  }
  d.ghost.style.left=d.x+'px';d.ghost.style.top=d.y+'px';findDestination(d);
};
orderGrid.onpointerup=e=>{
  const d=orderDrag;if(!d||e.pointerId!==d.id)return;
  if(d.ghost){d.x=e.clientX;d.y=e.clientY;findDestination(d)}
  const to=d.target?+d.target.dataset.position:null;
  cancelOrderDrag();
  if(!d.ghost)selectTile(d.from,e);
  else if(to!=null&&!d.items.includes(photos[to]))moveOrder(d.items,to);
  else showOrder('Urutan tidak berubah.',false);
};
orderGrid.onpointercancel=orderGrid.onlostpointercapture=e=>{
  if(orderDrag?.id===e.pointerId){cancelOrderDrag();showOrder('Urutan tidak berubah.',false)}
};


// Batch edits use the same media fields as the individual editor and the exporter.
const batchFields=['durationMode','customSeconds','customBeats','move','enter'];
const batchBox=$('batchBox');
let batchUnit='keep',batchItems=[];
function rememberBatch(items){
  rememberOrder();
  orderHistory.at(-1).edits=items.map(item=>({
    item,values:batchFields.map(k=>item[k])
  }));
}
function restoreBatch(edits){
  for(const {item,values} of edits)batchFields.forEach((key,i)=>{
    if(values[i]===undefined)delete item[key];else item[key]=values[i];
  });
}
function makeEffectMenu(id,names){
  const menu=$(id);
  for(const [value,name] of [['keep','Tetap'],['default','Ikuti album'],...Object.entries(names),['mix','Acak sebagian'],['random','Acak semua']])
    menu.add(new Option(name,value));
  menu.onchange=syncBatch;
}
makeEffectMenu('batchMotion',zoomNames);
makeEffectMenu('batchArrival',entranceNames);
function batchSeconds(){
  const raw=$('batchSeconds').value.trim().replace(',','.');
  return /^(?:\d+|\d*\.\d{1,2})$/.test(raw)&&+raw>=.1&&+raw<=600?+raw:null;
}
function syncBatch(){
  const sec=batchUnit==='seconds',beats=batchUnit==='beats',sync=inSync(),s=batchSeconds();
  for(const b of batchBox.querySelectorAll('[data-time]')){
    b.setAttribute('aria-pressed',String(b.dataset.time===batchUnit));
    b.disabled=b.dataset.time==='beats'&&!sync;
  }
  $('batchTimes').hidden=!sec;$('batchBeats').hidden=!beats;
  $('batchClip').hidden=!(sec||beats)||!batchItems.some(p=>p.v);
  for(const b of $('batchQuick').children)b.setAttribute('aria-pressed',String(+b.value===s));
  const msg=sec&&s==null?'Masukkan 0,1 sampai 600 detik, maksimal dua angka di belakang koma.':
    beats&&!sync?'Aktifkan Ikuti beat musik di tab Musik.':'';
  $('batchError').textContent=msg;
  $('batchSeconds').setAttribute('aria-invalid',String(sec&&s==null));
  $('batchReadout').textContent=beats?'≈ '+fmt(beatStep()*pulse($('batchBeats').value).beats)+' dtk':
    sec&&s!=null?shortNumber(s).replace('.',',')+' dtk':'';
  $('batchNote').textContent=sec?'Durasi ini berlaku untuk setiap foto dan video pilihan.':
    beats?'Pergantian mengikuti ketukan musik.':
    batchUnit==='auto'?'Kembali mengikuti jeda album dan pengaturan klip.':
    sync?'Durasi masing-masing tetap sama.':'Untuk memilih ketukan, aktifkan Ikuti beat musik di tab Musik.';
  $('applyBatch').disabled=!!msg||!batchItems.length||
    (batchUnit==='keep'&&$('batchMotion').value==='keep'&&$('batchArrival').value==='keep');
}
function openBatch(){
  if(!multiOrder||!picked.size||loading||pendingMove||replaceRequest||batchBox.open)return;
  cancelOrderDrag();batchItems=pickedItems();batchUnit='keep';
  const n=batchItems.length,v=batchItems.filter(p=>p.v).length;
  $('batchWhich').textContent=[n>v?(n-v)+' foto':'',v?v+' video':''].filter(Boolean).join(' dan ')+' dipilih';
  $('batchStrip').replaceChildren();
  for(const p of batchItems.slice(0,3)){
    const img=new Image();img.alt='';img.src=p.thumb;$('batchStrip').append(img);
  }
  const common=batchItems[0];
  const same=key=>batchItems.every(p=>p[key]===common[key]);
  $('batchSeconds').value=same('customSeconds')&&common.customSeconds&&common.customSeconds<=600?
    String(common.customSeconds).replace('.',','):'2';
  $('batchBeats').replaceChildren(...divisions.map(d=>new Option(d.label+' ketukan  ·  ≈ '+fmt(beatStep()*d.beats)+' dtk',d.id)));
  $('batchBeats').value=same('customBeats')&&common.customBeats||albumBeat().id;
  $('batchMotion').value=$('batchArrival').value='keep';
  $('applyBatch').textContent='Terapkan ke '+n+' media';
  syncBatch();batchBox.showModal();batchBox.scrollTop=0;
}
$('groupEdit').onclick=openBatch;
$('editBasic').onclick=()=>multiOrder&&picked.size?openBatch():showTool('edit');
$('cancelBatch').onclick=()=>batchBox.close();
batchBox.onclose=()=>{batchItems=[];$('batchStrip').replaceChildren()};
for(const b of batchBox.querySelectorAll('[data-time]'))b.onclick=()=>{batchUnit=b.dataset.time;syncBatch()};
$('batchSeconds').oninput=$('batchBeats').onchange=syncBatch;
for(const b of $('batchQuick').children)b.onclick=()=>{
  $('batchSeconds').value=b.value.replace('.',',');syncBatch();
};
function batchEffect(items,key,value){
  if(value==='keep')return;
  const random=value==='random'||value==='mix';
  const off=key==='move'?'off':'cut';
  const choices=Object.keys(key==='move'?zoomNames:entranceNames).filter(v=>v!==off);
  const subset=value==='mix'?chooseSome(items.length,items.length===1?1:3):null;
  let prior;
  items.forEach((p,i)=>{
    const result=!random?value:subset&&!subset.has(i)?off:pick(choices.filter(v=>v!==prior));
    p[key]=result;if(result!==off)prior=result;
  });
}
function applyBatchChanges(items,unit,seconds,beats,motion,arrival){
  for(const p of items){
    if(unit!=='keep')p.durationMode=unit;
    if(unit==='seconds')p.customSeconds=seconds;
    if(unit==='beats')p.customBeats=beats;
  }
  batchEffect(items,'move',motion);
  batchEffect(items,'enter',arrival);
}
$('applyBatch').onclick=()=>{
  if(!batchBox.open||loading||toolMode!=='order')return;
  syncBatch();if($('applyBatch').disabled)return;
  const items=pickedItems();
  if(items.length!==batchItems.length||items.some((p,i)=>p!==batchItems[i]))return;
  rememberBatch(items);
  applyBatchChanges(items,batchUnit,batchSeconds(),$('batchBeats').value,$('batchMotion').value,$('batchArrival').value);
  batchBox.close();
  redrawOrder(items[0],'Pengaturan diterapkan ke '+items.length+' media.',orderGrid.scrollTop,false);
};
