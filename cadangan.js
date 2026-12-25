// Cadangan pribadi. Aplikasi mempertahankan data lama di lokasi aslinya.
;(()=>{
'use strict';
const config={"id": "recap-vina", "name": "Bingkai Biru", "key": null, "format": ".recap", "accent": "#2658ac", "anchor": ".projectActions", "watch": null, "detail": "Proyek aktif tersimpan otomatis di browser. File .recap memuat foto, audio, dan pengaturan proyek. Pastikan ruang penyimpanan cukup.", "css": ".projectActions{flex-wrap:wrap}.projectActions [data-salinan]{background:white!important}"};
const {id,name,key,accent,detail,format}=config;
const metaKey='salinan.v1.'+id;
const DAY=86400000, today=()=>Date.now();
const date=t=>t?new Date(t).toLocaleDateString('id-ID',{day:'numeric',month:'long',year:'numeric'}):'Belum pernah';
const when=t=>t?date(t)+' · '+new Date(t).toLocaleTimeString('id-ID',{hour:'2-digit',minute:'2-digit'}):'Belum pernah';
const rec=id==='recap-vina',pijar=id==='pijar-studio',ayo=id==='ayo-belajar',rona=id==='rona-harian';
const host=document.createElement('div');host.id='salinan-data';
document.body.append(host);
const root=host.attachShadow({mode:'open'});
const q=s=>root.querySelector(s);
const disk=`<svg aria-hidden="true" viewBox="0 0 24 24" width="21" height="21" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><path d="M3 5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V5ZM7 3v6h9V3M7 21v-7h10v7"/></svg>`;
root.innerHTML=`<style>
:host{all:initial;--ink:#273644;--a:${pijar?'#6942ac':accent};--lite:color-mix(in srgb,var(--a) 8%,white);font:15px/1.5 system-ui,sans-serif;color:var(--ink)}
*{box-sizing:border-box}[hidden]{display:none!important}
dialog{padding:0;border:none;border-radius:22px;color:inherit;box-shadow:0 24px 100px #13244540;width:min(466px,calc(100vw - 24px));max-height:92vh;max-height:92dvh;overscroll-behavior:contain;font:inherit;background:white;text-align:left}
dialog::backdrop{background:#1822346b;backdrop-filter:blur(2px)}
.content{padding:23px}h2{font-size:1.38rem;letter-spacing:-.6px;line-height:1.2;margin:4px 0;color:var(--ink)}p{margin:11px 0 16px}
h3{font-size:1rem;margin:0 0 5px}.sub{font-size:.88rem;color:#506172}.app{font-size:.9rem;color:var(--a);font-weight:700}
button{cursor:pointer;font:inherit;font-weight:650;color:var(--a);padding:11px 15px;min-height:44px;border:1px solid #dfe4e8;background:white;border-radius:12px;line-height:1.35}
button:hover{filter:brightness(.97)}button:disabled{opacity:.55;cursor:wait}
button:focus-visible{outline:3px solid #97bbe0;outline-offset:2px}
.close{float:right;font-size:23px;padding:0;border:0;width:38px;min-height:38px;border-radius:50%;background:#f4f5f6;color:var(--ink)}
.primary{background:var(--a);color:white;border:1px solid transparent}
.pair{display:grid;grid-template-columns:1fr 1fr;gap:9px;margin:15px 0}
.info{padding:14px 15px;border-radius:14px;background:var(--lite,#f1f5f5);border:1px solid #1627460d}
.line{display:flex;gap:10px;align-items:center;color:var(--a);font-weight:700}.line svg{flex-shrink:0}
.info time{font-size:.94rem;color:var(--ink);display:block;margin:3px 0}
.info .sub{display:block;margin-top:6px}#notice:empty{display:none}#notice{font-weight:600;font-size:.93rem;margin:12px 0;color:#7d4024}
details{border-top:1px solid #edf0f1;margin:12px 0;padding-top:10px}summary{font-weight:650;color:var(--a);cursor:pointer}ol{padding-left:20px}li+li{margin-top:5px}
#review{overflow-wrap:anywhere;border:1px solid #edc693;background:#fff9f1;padding:14px;border-radius:14px}
#review p{margin:8px 0}#review .pair{margin-bottom:0}
#remind{position:fixed;z-index:2147483000;right:16px;bottom:max(18px,env(safe-area-inset-bottom));background:white;padding:17px 19px;width:min(374px,calc(100vw - 32px));border-radius:18px;border:1px solid #cfdadf;box-shadow:0 12px 38px #1d324a30}#remind .pair{margin-bottom:0}
#remind p{margin:6px 0 10px}
@media(max-width:620px){.content{padding:18px}#remind{bottom:calc(84px + env(safe-area-inset-bottom))}.pair button{font-size:14px;padding:10px 7px}}
@media print{#remind,dialog{display:none!important}}
</style>
<aside id="remind" hidden role="status"><h3>Waktunya mencadangkan data</h3><p class="sub" id="reason"></p><div class="pair"><button id="later">Besok saja</button><button class="primary" id="now">Buka cadangan</button></div></aside>
<dialog aria-labelledby="judul"><div class="content">
<button id="close" class="close" aria-label="Tutup cadangan">×</button>
<div class="app">${name}</div><h2 id="judul">Cadangan &amp; pemulihan</h2>
<p class="sub">${detail}</p>
<div class="info"><div class="line">${disk} Unduhan cadangan terakhir</div><time id="date"></time>
<span id="next" class="sub"></span><span id="activity" class="sub"></span></div>
<div class="pair"><button class="primary" id="out">Unduh cadangan</button><button id="in">Pulihkan dari file</button></div>
<input type="file" accept=".json,application/json" id="file" hidden>
<div id="review" hidden><h3>Periksa cadangan</h3><p id="summary"></p>
<p class="sub">Pemulihan mengganti data ${name} di browser ini. Unduh salinan data yang sekarang sebelum melanjutkan.</p>
<div class="pair"><button id="abort">Batal</button><button class="primary" id="apply">Ganti dan pulihkan</button></div></div>
<p id="notice" role="status"></p>
<details><summary>Cara pindah perangkat</summary><ol class="sub">
<li>Di perangkat lama, unduh cadangan ${format}. Cek file di folder Unduhan.</li>
<li>Pindahkan file secara pribadi. Buka ${name} di perangkat tujuan.</li>
<li>Buka Cadangan, pilih Pulihkan dari file, lalu pilih file tadi. Periksa hasilnya sebelum menghapus data lama.</li></ol></details>
<div class="sub">Penyimpanan lokal di browser ini. Tidak ada sinkronisasi antarperangkat. File cadangan tidak dienkripsi. Simpan di tempat pribadi.</div>
</div></dialog>`;
const dlg=q('dialog');
let prefs={},available=true,pending=null,blocked=false;
try{prefs=JSON.parse(localStorage.getItem(metaKey)||'{}')||{}}catch{available=false}
function meta(){
  try{localStorage.setItem(metaKey,JSON.stringify(prefs));return true}
  catch{available=false;return false}
}
function warning(t){q('#notice').textContent=t||''}
function showDates(){
  q('#date').textContent=when(prefs.last);
  const next=(prefs.last||prefs.start)+30*DAY;
  q('#next').textContent=available?'Pengingat '+(today()>=next?'sudah jatuh tempo.':'saat web dibuka mulai '+date(next)+'.'):'Izin penyimpanan tidak tersedia. Unduh salinan sebelum menutup web.';
  q('#activity').textContent=prefs.restored?'Terakhir dipulihkan '+when(prefs.restored):'';
}
function exported(){
  prefs.last=today();prefs.later=0;meta();q('#remind').hidden=true;
  showDates();warning('Unduhan diminta. Pastikan file ada di folder Unduhan sebelum menutup web.');
}
function restored(){prefs.restored=today();meta();showDates()}
function reminder(){
  const due=(prefs.last||prefs.start)+30*DAY;
  q('#remind').hidden=!available||dlg.open||today()<due||today()<(prefs.later||0);
  q('#reason').textContent=prefs.last?'Cadangan '+name+' terakhir pada '+date(prefs.last)+'. Simpan salinan terbaru.':'Sudah 30 hari sejak pengingat '+name+' diaktifkan. Simpan salinan pertamamu.';
}
function open(){
  q('#remind').hidden=true;pending=null;q('#review').hidden=true;
  warning('');showDates();if(!dlg.open)dlg.showModal();
}
function printError(e){warning(e?.message||'Tidak dapat memproses cadangan ini. Data lama tetap ada.')}
function readData(){
  if(ayo)return {favorites:JSON.parse(localStorage.getItem(key)||'[]'),sound:localStorage.getItem('ayobelajar.suara.v1')||'on'};
  const raw=localStorage.getItem(key);
  if(raw===null){
    if(rona)return Core.initial();
    return JSON.parse(JSON.stringify(db));
  }
  const data=JSON.parse(raw);
  if(['haru','lingualab','ruangmangsa'].includes(id))return {...JSON.parse(JSON.stringify(db)),...data};
  return data
}
function validate(d){
  function need(ok){if(!ok)throw Error('Isi file tidak sesuai dengan '+name+'. Data saat ini tidak berubah.')}
  const obj=v=>v&&typeof v==='object'&&!Array.isArray(v);
  const arr=(...keys)=>keys.every(k=>Array.isArray(d[k]));
  const integers=a=>a.every(x=>Number.isSafeInteger(x)&&x>=0);
  const strs=a=>a.every(x=>typeof x==='string');
  function inspect(v,level){
    need(level<70);
    if(v&&typeof v==='object'){
      for(const k of Object.keys(v)){
        need(!['__proto__','prototype','constructor'].includes(k));
        inspect(v[k],level+1)
      }
    }
  }
  need(obj(d));inspect(d,0);
  if(['haru','lingualab','ruangmangsa'].includes(id)){
    const safe=(v,where)=>{
      if(typeof v==='string'&&!where)need(!/[<>]/.test(v));
      else if(v&&typeof v==='object')for(const [k,x] of Object.entries(v)){
        need(!/[<>]/.test(k));safe(x,where||['notes','name','text','more','draft','answers','data'].includes(k))
      }
    };
    safe(d,false)
  }
  if(rona)return Core.parseBackup(d);
  if(ayo){need(arr('favorites')&&strs(d.favorites)&&d.favorites.every(x=>/^[ig]\d+$/.test(x))&&['on','off'].includes(d.sound));}
  if(id==='haru'){
    need(typeof d.name==='string'&&d.name.trim()&&arr('done','saved','practice','dates','quiz','gallery','learned')&&strs(d.saved));
    need(d.gallery.every(x=>obj(x)&&typeof x.c==='string'&&!/["<>]/.test(x.c+x.date)&&typeof x.data==='string'&&/^data:image\/png;base64,[\w+/=]+$/.test(x.data)));
    need(typeof d.last==='string'&&d.last.length>0&&!/[<>"']/.test(d.last)&&integers(d.done)&&strs(d.practice)&&strs(d.dates)&&integers(d.learned));
    const isStroke=s=>obj(s)&&/^#[a-f\d]{6}$/i.test(s.color)&&Array.isArray(s.points)&&s.points.every(p=>Array.isArray(p)&&p.length===2&&p.every(Number.isFinite));
    if(d.inkDrafts)need(Array.isArray(d.inkDrafts)&&d.inkDrafts.every(x=>Array.isArray(x)&&typeof x[0]==='string'&&Array.isArray(x[1]?.lines)&&Array.isArray(x[1]?.redo)&&x[1].lines.every(isStroke)&&x[1].redo.every(isStroke)));
  }
  if(id==='lingualab'){
    need(typeof d.name==='string'&&arr('saved','scores')&&strs(d.saved)&&obj(d.days)&&obj(d.done)&&obj(d.draft)&&obj(d.errors));
    if(d.program)need(obj(d.program)&&obj(d.program.finished)&&obj(d.program.notes)&&obj(d.program.answers)&&obj(d.program.checks)&&obj(d.program.attempts));
  }
  if(id==='vina-studio'){
    need(arr('fav','recent')&&integers(d.fav)&&integers(d.recent)&&[...d.fav,...d.recent].every(x=>x<tools.length));
    for(const k of [1,11,12,15,16,19,21,23])if(k in d)need(Array.isArray(d[k])&&d[k].every(x=>obj(x)&&Array.isArray(x.v)&&strs(x.v)));
  }
  if(id==='ruangmangsa'){
    need(arr('saved','learn','known','retry','wrong','scores','passed','read','history')&&obj(d.notes)&&obj(d.stats));
    need(d.history.every(x=>obj(x)&&typeof x.date==='string'&&!/[<>]/.test(x.date)));
    if(d.simulasi){let v=d.simulasi.viva;need(obj(v)&&Array.isArray(v.q)&&integers(v.q)&&v.q.every(i=>i<vivaBank.length)&&v.q.length===v.items?.length&&v.q[v.num]!==undefined&&v.items.every(x=>typeof x.text==='string'&&typeof x.more==='string'&&Array.isArray(x.checks)))}
  }
  return d
}
function describe(d){
  if(rona)return Object.keys(d.drafts||{}).length+' draf, '+Object.keys(d.days).length+' hari di jurnal, '+d.periods.length+' periode haid'+(d.qada?', sisa qada '+Core.qadaBalance(d,Core.now()).left+' hari.':'.');
  if(ayo)return d.favorites.length+' favorit. Suara '+(d.sound==='off'?'mati.':'aktif.');
  if(id==='haru')return d.done.length+' hari selesai, '+d.gallery.length+' gambar dan '+d.quiz.length+' hasil kuis.';
  if(id==='lingualab')return Object.keys(d.done).length+' materi selesai, '+d.scores.length+' hasil kuis dan '+d.saved.length+' favorit.';
  if(id==='vina-studio')return d.fav.length+' favorit dan '+Object.keys(d).filter(k=>/^\d+$/.test(k)).reduce((n,k)=>n+d[k].length,0)+' entri.';
  return d.learn.length+' mangsa, '+d.scores.length+' kuis dan '+d.history.length+' riwayat sidang.';
}
function io(){
  if(ayo)return [localStorage.getItem(key),localStorage.getItem('ayobelajar.suara.v1')];
  return [localStorage.getItem(key)]
}
function update(d){
  const previous=io();
  const values=ayo?[JSON.stringify(d.favorites),d.sound]:[JSON.stringify(d)];
  const keys=[key,'ayobelajar.suara.v1'];
  let i=0;
  try{for(;i<values.length;i++)localStorage.setItem(keys[i],values[i])}
  catch(err){
    while(i-->0){if(previous[i]==null)localStorage.removeItem(keys[i]);else localStorage.setItem(keys[i],previous[i])}
    throw Error('Penyimpanan tidak cukup atau diblokir. Pemulihan dibatalkan.')
  }
}
async function download(){
  if(rec||pijar){
    const b=document.querySelector(rec?'#backupDraft':'#saveProject');
    if(!b||b.disabled){warning('Tambahkan media atau tunggu sampai penyimpanan selesai.');return}
    b.click();return
  }
  try{
    const payload=readData();
    if(rona)validate(payload);
    let editor,limited=false;
    if(id==='vina-studio'){
      try{editor=VinaLayer.validate(await VinaLayer.all())}
      catch{if(!confirm('Draf gambar tidak bisa dibaca. Unduh data lainnya saja?'))return;limited=true}
    }
    const a=document.createElement('a');
    a.href=URL.createObjectURL(new Blob([JSON.stringify({app:id,format:'salinan-v1',created:new Date().toISOString(),data:payload,editor})],{type:'application/json'}));
    a.download=id+'-'+new Date().toISOString().replace(/[T:.]/g,'-').slice(0,19)+'.json';
    root.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),30000);if(limited)warning("Hanya data tanpa draf gambar yang diunduh. Periksa izin penyimpanan.");else exported();
  }catch(e){printError(e)}
}
q('#out').onclick=download;
q('#in').onclick=()=>{
  if(rec||pijar){
    const b=document.querySelector(rec?'#loadBackup':'#loadProject');
    if(!b||b.disabled)return warning('Tunggu proses penyimpanan atau ekspor selesai.');
    dlg.close();b.click();return
  }
  q('#file').click()
};
q('#file').onchange=async e=>{
  const f=e.target.files[0];e.target.value='';if(!f)return;
  pending=null;q('#review').hidden=true;warning('');
  try{
    if(f.size>64*1024*1024&&id!=="vina-studio")throw Error('File terlalu besar untuk cadangan JSON.');
    const raw=JSON.parse((await f.text()).replace(/^\uFEFF/,''));
    const wrapped=raw?.format==='salinan-v1';
    if(wrapped&&raw.app!==id)throw Error('File ini berasal dari web lain. Pilih cadangan '+name+'.');
    const data=validate(wrapped?raw.data:raw);
    const editor=id==='vina-studio'&&wrapped&&raw.editor!=null?VinaLayer.validate(raw.editor):null;
    const info=describe(data)+(editor?' Draf gambar dari '+editor.length+' alat.':'');
    pending={data,editor,before:JSON.stringify(io())};
    q('#summary').textContent=f.name+' · '+info;
    q('#review').hidden=false;q('#abort').focus();
  }catch(err){warning('File belum bisa dipulihkan. Pilih cadangan JSON milik '+name+'. Data saat ini tetap ada.')}
};
q('#apply').onclick=async()=>{
  if(!pending||blocked)return;
  try{
    if(pending.before!==JSON.stringify(io()))throw Error('Ada perubahan baru. Pilih ulang cadangan dan periksa isinya.');
    blocked=true;
    const next=pending;
    const apply=()=>{
      if(pending!==next||next.before!==JSON.stringify(io()))throw Error('Data berubah, periksa ulang file.');
      update(next.data);
    };
    if(next.editor)await VinaLayer.restore(next.editor,apply);else apply();
    restored();pending=null;
    window.__restoringCopy=true;location.reload();
  }catch(e){blocked=false;printError(e)}
};
q('#abort').onclick=()=>{pending=null;q('#review').hidden=true;warning('Pemulihan dibatalkan. Data tidak berubah.')};
q('#close').onclick=()=>dlg.close();
q('#now').onclick=open;
q('#later').onclick=()=>{prefs.later=today()+DAY;meta();q('#remind').hidden=true};
root.addEventListener('keydown',e=>e.stopPropagation());
root.addEventListener('click',e=>e.stopPropagation());
document.addEventListener('click',e=>{
  if(e.target.closest?.('[data-salinan]')){e.preventDefault();e.stopImmediatePropagation();open()}
},true);
window.Salinan={open,exported,restored,warning,download};
// Tombol disisipkan pada bilah alat yang sama saat halaman berganti.
const anchor=config.anchor;
function mount(){
  const bar=document.querySelector(anchor);
  if(!bar||bar.querySelector('[data-salinan]'))return;
  const b=document.createElement('button');b.type='button';b.dataset.salinan='';b.title='Cadangan dan pemulihan';b.setAttribute('aria-label','Cadangan dan pemulihan');
  b.innerHTML=disk+'<span>Cadangan</span>';
  if(id==='vina-studio'||id==='pijar-studio'||id==='recap-vina'||ayo){bar.append(b)}
  else bar.prepend(b)
}
const css=document.createElement('style');
css.textContent=`[data-salinan]{display:inline-flex!important;align-items:center!important;justify-content:center!important;gap:6px!important;font:600 14px/1.2 system-ui,sans-serif!important;flex:none!important;min-width:36px!important;width:auto!important;padding:8px 10px!important;min-height:36px!important;height:auto!important;background:${accent}12!important;color:${accent}!important;border:1px solid ${accent}28!important;border-radius:12px!important;cursor:pointer!important;margin:0!important}
[data-salinan] svg{height:19px!important;width:19px!important;display:block!important;fill:none!important;stroke:currentColor!important}
[data-salinan]:hover{background:${accent}20!important}
[data-salinan] span{display:initial!important}
[data-salinan]:focus-visible{outline:3px solid ${accent}!important;outline-offset:2px}
@media(max-width:1270px){header [data-salinan] span{display:none!important}header [data-salinan]{padding:7px!important}}
@media(max-width:550px){header [data-salinan]{margin:0!important}.account:has([data-salinan]),#profile:has([data-salinan]),#actions:has([data-salinan]),#tools:has([data-salinan]){gap:6px!important}}
@media print{[data-salinan]{display:none!important}}
${config.css||''}`;
document.head.append(css);mount();
if(config.watch)new MutationObserver(mount).observe(document.querySelector(config.watch),{childList:true,subtree:true});


if(!prefs.start){prefs.start=today();meta()}
reminder();
window.addEventListener('pageshow',reminder);
window.addEventListener('storage',e=>{if(e.key===metaKey&&e.newValue){prefs=JSON.parse(e.newValue);reminder()}});
document.addEventListener('visibilitychange',()=>{if(!document.hidden)reminder()});
})();
