import PaperAlignment.CommonPhiReady

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact Alarm
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiViewFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

theorem phiBounded {j : ℕ} (hj : j ≤ a.grid.k) (z : Space Ω) :
    ‖((h.phiStrip hₐ).pre j).V z‖ ≤ q.setup.potential/a.startTime := by
  let f := m.rawRule W a.grid (matrixHeat Gₐ hₐ) (⌊n⌋₊:ℝ)
  let hn := a.rolling_good.2.1.1
  let c (i : ℕ) := 4*q.setup.M/a.grid.t (i+1)
  have hc (i : ℕ) : 0 ≤ c i :=
    div_nonneg (mul_nonneg (by norm_num) q.setup.nonneg) (a.grid.pos _).le
  have hh : ‖((h.phiStrip hₐ).pre j).V z‖ ≤
      ‖h.base.V z‖ + ∑ i ∈ Finset.range j, c i := by
    induction j with
    | zero => rw [Finset.sum_range_zero,add_zero]; exact le_rfl
    | succ i ih =>
      rw [Finset.sum_range_succ,← add_assoc]
      have hU : ‖(Phi.change f a.grid hₐ hn h.base z i).U‖ ≤ c i :=
        (Phi.correction_bound f a.grid hₐ hn h.base z i).trans
          (div_le_div_of_nonneg_right (by linarith only [q.setup.nonneg]) (a.grid.pos _).le)
      exact (norm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hj)) hU)
  apply (le_div_iff₀ a.startTime_pos).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hh a.startTime_pos.le).trans ?_
  rw [mul_add]
  have budget : 1/8 + a.startTime * (∑ i ∈ Finset.range a.grid.k, c i) ≤ q.setup.potential :=
    (f.flow a.grid hn h.base).budget h.base
  exact (add_le_add (h.bounded_input z) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun i _ _ => hc i))
    a.startTime_pos.le)).trans budget

open scoped ContinuousMap
local instance commonPhiViewSpace : MeasurableSpace C(UnitTorus,ℝ) := borel _
local instance commonPhiViewBorel : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩
theorem phiStrongPre (j : ℕ) : StronglyMeasurable ((h.phiStrip hₐ).pre j).V := by
  let f := m.rawRule W a.grid (matrixHeat Gₐ hₐ) (⌊n⌋₊:ℝ)
  let d := h.base
  let hn := a.rolling_good.2.1.1
  induction j with
  | zero =>
    exact (Seed.continuous_potential B h.data.i.strength h.data.i.ε (h.data.c-1)).neg.comp_stronglyMeasurable
      (Resampling.field_measurable φ (Seed.copy W 0) h.data.i).stronglyMeasurable
  | succ k ih =>
    let b := (h.phiStrip hₐ).pre k
    let T := Phi.operator hₐ (a.grid.pos (k+1)) hn
    let U := Gauge.insertCLM q.setup.M (a.grid.t (k+1)) T
    have he : ((h.phiStrip hₐ).pre (k+1)).V = fun z => b.V z + U (f.m k b z) := rfl
    rw [he]
    exact ih.add (U.continuous.comp_stronglyMeasurable (f.meas k b).stronglyMeasurable)

theorem phiStrongView {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) :
    StronglyMeasurable (h.phiView hₐ hj hs).resolved :=
  (h.phiView hₐ hj hs).strong (h.phiStrongPre hₐ j)

#print axioms phiStrongView
#print axioms phiBounded
end Allowed
end Critical.Shield.Prescribed
