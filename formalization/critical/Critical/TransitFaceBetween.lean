import Critical.TransitFaceInterval

/-! No internal assumption on the mass interval is needed. The
direction of the physical derivative excludes an upward crossing
of either edge of the stopped band. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitFaceBetweenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}


open Critical.Shooting
variable {c R : ℝ} {F : ℝ → ℝ}

theorem face_between (hh : GateWindow W φ m B J R (scale i.last))
    (hi : 1 ≤ i.length) (hN : 1 ≤ scale i.last) (hj : b.M < J)
    (g : Gauge W φ m.half B i.length)
    (hs : ∀ t ∈ points (b.ends i), Trajectory.Body.Safe (d.s.β/2) J i.length (Trajectory.Body.entry i t))
    (hcut : ∀ t ∈ points (b.ends i), CutSignal (g.sample (Trajectory.Body.entry i t)) P
      R (-d.s.β*scale i.last) (F t))
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (hw : Nonempty (Mesh s.setup (scale i.last) (micro (2+1) B i)))
    (hk : GateLinks W φ m B i.length) (hf : FaceBox W φ m B (4*R) b i)
    (hmass : ∀ t ∈ points (b.ends i), |t| ≤ 2*Real.exp (2*i.length))
    (hdef : |i.y/i.length-1| ≤ 1/Real.sqrt i.length)
    (hseg : (p.installed f A z J).EndSegments φ W d B s m J (4*R) i.last)
    (hc : Record.Corridor i.length i)
    (hF : ContinuousOn F (points (b.ends i)))
    (h₁ : c ∈ points (b.ends i)) (h₂ : x ∈ points (b.ends i))
    (h₃ : |F c| ≤ 7/8*R) (h₄ : |F x| ≤ 7/8*R) :
    ∀ t ∈ uIcc c x, |F t| ≤ R := by
  let v := p.installed f A z J
  let G := fun t => Real.exp (-d.s.β*scale i.last)^2 *
    v.physicalMean φ W d B s m (v.radialChoice d B s) i.last i 1 t / i.variance
  have hd : uIcc c x ⊆ points (b.ends i) := uIcc_subset_Icc h₁ h₂
  refine band_between_margin (G := G) (hF.mono hd)
    (by linarith only [hh.radius]) ?_ ?_ h₃ h₄
  · intro t ht hu
    exact p.face_mean f A z hh hi g (hs t (hd ht)) (hcut t (hd ht)) hu hn hw hk hf (hd ht)
      (hmass t (hd ht))
  intro a y he ha hu
  have hy := he.trans hd
  have hm := hmass y (hy (right_mem_Icc.mpr ha))
  have ho : uIoo a y ⊆ Icc a y := by rw [uIoo_of_le ha]; exact Ioo_subset_Icc_self
  have ht := p.face_interval f A z hh hi hj g hs hcut (ho.trans hy) (fun t ht => hu t (ho ht)) hc hm
  obtain ⟨hl,hr⟩ := i.dyadic hi
  have hsl := hseg i.last le_rfl (v.terminalPoint i y hc hm) hl hr.le a
    (hmass a (hy (left_mem_Icc.mpr ha))) (v.short_terminal hc hm hdef) ht
  have hη : 0 < v.η := z.pos
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hη.le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hsl.falls (mul_pos s.beta (scale_pos _)) i.length_pos (by linarith only [hp]) ha)
    (sq_nonneg _)) i.variance_pos.le

end Batch
end Critical.Shield.Method.Vary
