import PaperAlignment.CommonPrescribedDynamic
import PaperAlignment.CommonPrescribedStripMeasured
import Critical.MeterRisk

/-! Measurable safe sets and their probability on the full product strip. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedRiskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ

open Tangent
namespace Plane
variable (h : Plane s hₐ w) {k : ℕ}

def failure (j : ℕ) (z : Space Ω) (y : UnitTorus) :=
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  Screen.rayleigh (decisionMatrix) (Screen.form ((h.stage j).A z)) t (testing (m.width.B*r) y) <
    6*(10*q.setup.δ) ∧ (m.probes r).run (h.stage j) (decisionMatrix) t
      (m.C*(⌊A⌋₊:ℝ)*r) z y < 2*m.H

def localFailure (j : ℕ) (i : Fin (s.grid.tiles j).n) :=
  {z : Space Ω | ∃ y, dist y ((s.grid.tiles j).center i) ≤ Real.sqrt (s.grid.t (j+1)) ∧
    h.failure j z y}


def fault (j : ℕ) :=
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  Gauge.Strike.zone (h.stage j) (decisionMatrix) (m.probes r) t (10*q.setup.δ)
    (m.width.B*r) (m.C*(⌊A⌋₊:ℝ)*r) m.H

theorem fault_meas (hj : j < s.grid.k) : MeasurableSet (h.fault j) :=
  Gauge.Strike.zone_meas _ _ _ _ _ _ (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (h.decision_gap hj) (h.allowed.strong_pre hₐ j)

theorem clean_of_pass (j : ℕ) {z : Space Ω} (hz : z ∉ h.fault j) : h.Clean j z := by
  intro y
  by_contra! h'
  exact hz ⟨y,h'⟩

theorem fault_probability (j : ℕ) :
    (supply P).real (h.fault j) ≤ ∑ i, (supply P).real (h.localFailure j i) := by
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (h.localFailure j))
  rintro z ⟨y,hy⟩
  exact mem_iUnion.mpr ⟨(s.grid.tiles j).label y,y,(s.grid.tiles j).near y,hy⟩

def clip := changed φ (Seed.copy W 0) (B/2) h.toPosition.data.i

theorem clip_meas : MeasurableSet h.clip :=
  (bareLoss_measurable h.toPosition.data.i B).preimage
    (Resampling.field_measurable φ (Seed.copy W 0) h.toPosition.data.i)

theorem dry_of_pass {z : Space Ω} (hz : z ∉ h.clip) : h.toPosition.Dry z := by
  rw [h.toPosition.dry_iff]
  intro y
  have hb := (s.start 0).hb
  change ¬ clampedPotential (B/2) h.toPosition.data.i.strength h.toPosition.data.i.ε
    (h.toPosition.field z) ≠ rawPotential h.toPosition.data.i.strength h.toPosition.data.i.ε
      (h.toPosition.field z) at hz
  exact ((clampedPotential_eq_iff (half_pos hb).le _).mp (not_not.mp hz) y).trans_lt
    (div_lt_div_of_pos_right (half_lt_self hb) (sq_pos_of_pos h.toPosition.data.i.positive))

def safe (k : ℕ) := (h.clip ∪ ⋃ j ∈ Finset.range k, h.fault j)ᶜ

theorem safe_meas (hk : k ≤ s.grid.k) : MeasurableSet (h.safe k) :=
  (h.clip_meas.union ((Finset.range k).measurableSet_biUnion (fun j hj =>
    h.fault_meas ((Finset.mem_range.mp hj).trans_le hk)))).compl

theorem safe_good {z : Space Ω} (hz : z ∈ h.safe k) : h.Safe k z :=
  ⟨h.dry_of_pass (fun he => hz (Or.inl he)), fun j hj =>
    h.clean_of_pass j (fun he => hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,he⟩)))⟩

def Exclusion (k : ℕ) (D : ℝ) : Prop :=
  ∀ j < k, ∀ i, (supply P).real (h.localFailure j i) ≤ Real.exp (-(D+13)*A)

private theorem time_count (s : Gauge W φ m B A) (ha : |q.setup.loss.K| ≤ A) :
    (s.grid.k:ℝ) ≤ Real.exp (5*A) := by
  refine s.grid.count.trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) s.pos.le).trans ?_)
  have hz := Real.add_one_le_exp (5*A/2)
  rw [show 5*A = 5*A/2+5*A/2 by ring,Real.exp_add]
  exact mul_self_le_mul_self s.pos.le (by linarith only [hz,s.pos])

theorem safe_price {D : ℝ} (hk : k ≤ s.grid.k) (ha : |q.setup.loss.K| ≤ A)
    (hc : (supply P).real (changed φ (Seed.copy W 0) (B/2) h.toPosition.data.i) ≤
      Real.exp (-(D+3)*A)) (he : h.Exclusion k D) :
    (supply P).real (h.safe k)ᶜ ≤ Real.exp (-(D+2)*A) := by
  let T := Real.exp (5*A)
  let F := Real.exp (-(D+13)*A)
  have ht : 0 ≤ T := (Real.exp_pos _).le
  have hf : 0 ≤ F := (Real.exp_pos _).le
  have hl (j) (hj : j ∈ Finset.range k) :
      (supply P).real (h.fault j) ≤ T*F := by
    have hu := Finset.mem_range.mp hj
    have hh := hu.trans_le hk
    refine (h.fault_probability j).trans ((Finset.sum_le_sum
      (fun i _ => he j hu i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn := cell_count s.grid j hh (by norm_num) (s.start 0).hb
      (record_length s.pos 0).ge s.pos.le (s.start 0).offset q.setup.short
    rw [record_length] at hn
    exact mul_le_mul_of_nonneg_right hn hf
  have hb : (supply P).real (⋃ j ∈ Finset.range k, h.fault j) ≤
      Real.exp (-(D+3)*A) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hl).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hi : (k:ℝ) ≤ s.grid.k := by exact_mod_cast hk
    refine (mul_le_mul_of_nonneg_right (hi.trans (time_count s ha)) (mul_nonneg ht hf)).trans_eq ?_
    unfold T F
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [safe,compl_compl]
  refine (measureReal_union_le _ _).trans ((add_le_add hc hb).trans ?_)
  rw [← two_mul]
  have h₂ : 2 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

#print axioms safe_price
end Plane
end Critical.Shield.Prescribed
