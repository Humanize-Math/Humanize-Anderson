import Critical.TransitFineSame

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineRootInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Sparse Tangent.Even Slice
open scoped ENNReal
namespace Room
variable (h : s.Room w) {x : ℝ} (p : s.Shot x) (v : Input)
    (V : ℕ → (ℕ → Ω) → UnitTorusOperator)
local notation "c₀" => h.contact p.bound p.arc
local notation "i₀" => s.grid.firstFace x
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "μ" => (Measure.restrict ν₀ (h.safe i₀))
local notation "K₀" => (1+6/β)^2

include h p in
private theorem face_cmp (hi : i₀ < s.grid.k) :
    (c₀).S ≤ s.grid.t (i₀+1) := by
  calc
    _ ≤ RealAxis.HeatSymbol.time (-s.grid.logPoint (i₀+1)) := by
      change RealAxis.HeatSymbol.time (-x) ≤ _
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr p.arc.2) _
    _ = _ := by rw [s.grid.logPoint_time,min_eq_left hi]

theorem tick_entry (hi : i₀ < s.grid.k) (ha : 40000 ≤ A) (z : ℕ → Ω) :
    |h.compressed hi v V z| ≤ (K₀)*Real.sqrt (Shot.energy (fineTime_pos s x)
      (sandwich (c₀) z v.2.1 (V i₀ z))) := by
  have hh := face_cmp h p hi
  have he : Shot.Sparse.fineTime A x ≤ stamp s i₀ := by
    rw [Shot.Sparse.fineTime,stamp,← p.contact_exp h]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (by norm_num)) (sq_nonneg _)
  have hc : s.grid.t (i₀+1) ≤ 2*(c₀).S := (Slice.growth s hi).trans
    (mul_le_mul_of_nonneg_left (s.grid.onArc p.bound p.arc).before (by norm_num))
  have hs := same_stage (h.faceContact hi) (c₀) z
    (ht:=fineTime_pos s x) (hu:=stamp_pos s i₀) rfl
    (by rwa [h.face_time hi]) (by rwa [h.face_time hi]) (fineTime_le p h ha) he v.2.1 (V i₀ z)
  rw [compressed,abs_of_nonneg (mul_nonneg (s.grid.pos _).le (norm_nonneg _)),mul_comm (K₀)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (s.grid.unit _ hi)).trans hs

theorem first_tick (hi : i₀ < s.grid.k) (ha : 40000 ≤ A)
    (hA : 18*K₀ ≤ A)
    (hm : AEStronglyMeasurable (fun z => sandwich (c₀) z v.2.1 (V i₀ z)) μ)
    (hf : FineEntries s w h x (fun z => sandwich (c₀) z v.2.1 (V i₀ z))) :
    eLpNorm (h.compressed hi v V) 32 μ ≤ ENNReal.ofReal (thermalBudget β A v) := by
  have he := filtered_energy (P:=Seed.product P) (fineTime_pos s x) hm
    (by positivity : 0 ≤ Real.exp (-A/6)/4) hf
  have hd := he.scale (K₀)
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hd
  have hl : K₀ * (Real.exp (-A/6)/4) ≤ thermalBudget β A v := by
    have hu : K₀ ≤ Real.exp (A/18) := by linarith only [hA,Real.add_one_le_exp (A/18)]
    have hp : Real.exp (-A/6)/4 ≤ Real.exp (-A/6) :=
      div_le_self (Real.exp_pos _).le (by norm_num)
    refine (mul_le_mul hu hp (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,show A/18 + -A/6 = -A/9 by ring]
    have := q.beta
    have := s.pos
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_mul_of_one_le_left
      (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
  have hh := (hd.mono hl).upper
  rw [Nat.cast_ofNat] at hh
  refine (eLpNorm_mono ?_).trans hh
  intro z
  rw [Real.norm_eq_abs,smul_eq_mul,Real.norm_of_nonneg
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
  exact h.tick_entry p v V hi ha z

end Room

end Gauge
end Critical.Shield.Method.Vary
