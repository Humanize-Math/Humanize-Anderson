import Critical.TransitPairFace
import Critical.TransitGatePhysical
import Critical.TransitBandLine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPairBridgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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




theorem GateMate.visible_at {b : Course (Space Ω) m.half} (h : GateMate a b)
    (hb : AdmissibleRecord W φ q.half m.half 2 B J b) :
    ∀ i ≤ a.r.k, ContinuousOn (heightAt a P i) (a.r.arc i) := by
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · rw [a.r.last_arc]
    exact continuousOn_singleton _ _
  apply ((visible hb i (h.shared i hi).1).mono (h.shared i hi).2.1).congr
  exact fun t _ => h.shared_height hi t

namespace Gauge

theorem point_mate (g : Gauge W φ m.half B L) (hl : L ≤ 2*N)
    {w : Record.Point L 2} (he : record g.pos x = w)
    {hn : 0 < (⌊w.i.length⌋₊:ℝ)} {r : Mesh q.setup N (micro (2+1) B w.i)} :
    GateMate (physical W φ m (2+1) B N w.i w.c (w.i.y*Real.sqrt w.G.det/L-1)
      (matrixCube_of_upper w.symm w.cube) hn r) (g.sample x) := by
  subst w
  exact Descent.HeldAt.mate g hl

theorem fibre_mate (g : Gauge W φ m.half B (scale j)) (hl : scale j ≤ 2*N)
    {z : Record.Box} {t : ℝ} (ht : |t| ≤ 2*Real.exp (2*scale j)) :
    let w := z.point j 2 (by norm_num)
    ∀ {hn : 0 < (⌊w.i.length⌋₊:ℝ)} {r : Mesh q.setup N (micro (2+1) B w.i)},
    GateMate (physical W φ m (2+1) B N w.i t (w.i.y*Real.sqrt w.G.det/scale j-1)
      (matrixCube_of_upper w.symm w.cube) hn r) (g.sample (massFibre j z t)) := by
  intro w hn r
  let y : Record.Point (scale j) 2 := { w with c := t, mass := ht }
  have he : record g.pos (massFibre j z t) = y := by
    obtain ⟨_,hi,hc,hG,_⟩ := massFibre_data z (by norm_num) rfl t ht
    have hu : ∀ a b : Record.Point (scale j) 2, a.i = b.i → a.c = b.c → a.G = b.G → a = b := by
      rintro ⟨a,c,G,_⟩ ⟨b,d,H,_⟩ rfl rfl rfl
      rfl
    exact hu _ _ hi hc hG
  exact g.point_mate hl he (hn:=hn) (r:=r)

end Gauge
end Critical.Shield.Method.Vary
