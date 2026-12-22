import Critical.TransitLevelTwice
import Critical.TransitPairFibreRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelFibreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 38000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace Gauge

def repeatGauge (g : Gauge W φ m.half B L) (hl : L = 2*N)
    {w : Record.Point L 2} (r₀ : Mesh q.setup N (micro (2+1) B w.i)) :
    Gauge W φ m.half B L :=
  { g with grid := { Half.repeatAt r₀ hl with
      start := by rw [(Half.repeatAt r₀ hl).start,micro,micro,w.size.length,record_length] } }

theorem course_screen (hl : L = 2*N)
    {w : Record.Point L 2} {hn : 0 < (⌊w.i.length⌋₊:ℝ)}
    {r₀ : Mesh q.setup N (micro (2+1) B w.i)}
    {r₁ : Mesh q.half.setup L (micro (2+1) B w.i)}
    {hs : Start φ (Seed.copy W 0) q.half.setup (2+1) B L w.i}
    (hk : r₀.k = r₁.k) (ht : r₀.t = r₁.t) :
    BelowLevel (physical W φ m (2+1) B N w.i w.c (w.i.y*Real.sqrt w.G.det/L-1)
      (matrixCube_of_upper w.symm w.cube) hn r₀) P R ↔
      BelowLevel (course W φ q.half m.half w r₁ hs w.c) P R := by
  have he : w.i.y*Real.sqrt w.G.det/L-1 = w.i.y*Real.sqrt w.G.det/w.i.length-1 := by
    rw [w.size.length]
  rw [he]
  exact Half.exact_screen (m:=m) (W:=W) (φ:=φ) (P:=P)
    (hG:=matrixCube_of_upper w.symm w.cube) (hn:=hn) (c:=w.c) (R:=R)
    (x:=w.i.y*Real.sqrt w.G.det/w.i.length-1) (s₁:=r₁) (r₁:=r₀) hl hk ht

theorem course_screen_eq (hl : L = 2*N)
    {w a : Record.Point L 2} (he : a = w) {hn : 0 < (⌊w.i.length⌋₊:ℝ)}
    {r₀ : Mesh q.setup N (micro (2+1) B w.i)}
    {r₁ : Mesh q.half.setup L (micro (2+1) B a.i)}
    {hs : Start φ (Seed.copy W 0) q.half.setup (2+1) B L a.i}
    (hk : r₀.k = r₁.k) (ht : r₀.t = r₁.t) :
    BelowLevel (physical W φ m (2+1) B N w.i w.c (w.i.y*Real.sqrt w.G.det/L-1)
      (matrixCube_of_upper w.symm w.cube) hn r₀) P R ↔
      BelowLevel (course W φ q.half m.half a r₁ hs a.c) P R := by
  subst w
  exact course_screen (m:=m) (W:=W) (φ:=φ) (w:=a) (hs:=hs)
    (R:=R) (hn:=hn) (r₀:=r₀) (r₁:=r₁) hl hk ht

theorem mesh_indices (g : Gauge W φ m B L) (x : State) :
    g.grid.k = (g.mesh x).k ∧ g.grid.t = (g.mesh x).t := by
  unfold mesh
  exact ⟨rfl,rfl⟩

theorem point_screen (g : Gauge W φ m.half B L) (hl : L = 2*N)
    {w : Record.Point L 2} (he : record g.pos x = w)
    {hn : 0 < (⌊w.i.length⌋₊:ℝ)} {r₀ : Mesh q.setup N (micro (2+1) B w.i)}
    (hk : r₀.k = g.grid.k) (ht : r₀.t = g.grid.t) :
    BelowLevel (physical W φ m (2+1) B N w.i w.c (w.i.y*Real.sqrt w.G.det/L-1)
      (matrixCube_of_upper w.symm w.cube) hn r₀) P R ↔ BelowLevel (g.sample x) P R := by
  exact course_screen_eq (m:=m) (W:=W) (φ:=φ) (w:=w) (a:=record g.pos x)
    (hs:=g.start x) (R:=R) (hn:=hn) (r₀:=r₀) (r₁:=g.mesh x) hl he
    (hk.trans (g.mesh_indices x).1) (ht.trans (g.mesh_indices x).2)

theorem fibre_screen (g : Gauge W φ m.half B (scale j)) (hl : scale j = 2*N)
    {z : Record.Box} {t : ℝ} (ht : |t| ≤ 2*Real.exp (2*scale j)) :
    let w := z.point j 2 (by norm_num)
    ∀ {hn : 0 < (⌊w.i.length⌋₊:ℝ)} {r₀ : Mesh q.setup N (micro (2+1) B w.i)},
    r₀.k = g.grid.k → r₀.t = g.grid.t →
    (BelowLevel (physical W φ m (2+1) B N w.i t (w.i.y*Real.sqrt w.G.det/scale j-1)
      (matrixCube_of_upper w.symm w.cube) hn r₀) P R ↔
      BelowLevel (g.sample (massFibre j z t)) P R) := by
  intro w hn r₀ hk heq
  let y : Record.Point (scale j) 2 := { w with c := t, mass := ht }
  have he : record g.pos (massFibre j z t) = y := by
    obtain ⟨_,hi,hc,hG,_⟩ := massFibre_data z (by norm_num) rfl t ht
    have hu : ∀ a b : Record.Point (scale j) 2, a.i = b.i → a.c = b.c → a.G = b.G → a = b := by
      rintro ⟨a,c,G,_⟩ ⟨b,d,H,_⟩ rfl rfl rfl
      rfl
    exact hu _ _ hi hc hG
  exact g.point_screen (R:=R) hl he (hn:=hn) (r₀:=r₀) hk heq

end Gauge
end Critical.Shield.Method.Vary
