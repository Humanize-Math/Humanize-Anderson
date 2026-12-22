import Critical.Microscopic

/-! Initial admissibility is uniform in the whole physical mass interval
and in the actual noise sample. The threshold is chosen before the
microscopic constant, the mass corridor after both. -/
noncomputable section
namespace Critical.MassBox
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {φ : UnitTorusMollifier} (b : MassBox φ)

theorem choose (φ : UnitTorusMollifier) {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L)
    (minimum : ℝ) :
    ∃ b : MassBox φ, b.clip = L ∧ b.B = B ∧ minimum ≤ b.M := by
  let c := Real.sqrt ((1/8)/(L+1))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have he : c^2 = (1/8)/(L+1) := Real.sq_sqrt (by positivity)
  let w := 100*B + (4/3)*c^4*φ.exists_initialNoiseTest_scale.choose^2 + 1
  let α := (c*Real.exp (-1))^2
  have ha : 0 < α := by unfold α; positivity
  have hw : 0 < w := by unfold w; positivity
  let M := max minimum (w/α)
  have hm : 0 < M := (div_pos hw ha).trans_le (le_max_right _ _)
  have hs : L*c^2 ≤ 1/8 := by
    rw [he,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < L+1)]
    linarith
  have ht : w ≤ α*M := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  exact ⟨⟨B,M,L,c,⟨hB,hm,hL,hc⟩,hs,ht⟩,rfl,rfl,le_max_left _ _⟩

def time (i : Cutoff) := (b.ratio i * i.ε)^2

theorem time_positive (i : Cutoff) : 0 < b.time i :=
  sq_pos_of_pos (mul_pos (b.ratio_pos i) i.positive)

theorem time_eq (i : Cutoff) : b.time i =
    (b.c * Real.exp (-(⌊i.length⌋₊+1:ℝ)))^2 := by
  rw [time,ratio,i.radius_eq]

def U (i : Cutoff) (m : ℝ) (r : C(UnitTorus, ℂ)) :=
  initialEffectivePotential b.clip i.strength i.ε (m-1) r

def A (i : Cutoff) (m : ℝ) (r : C(UnitTorus, ℂ)) :=
  screenedOperator 1 (b.time i) zero_lt_one (b.time_positive i) (b.U i m r)

def R (i : Cutoff) (m : ℝ) (r : C(UnitTorus, ℂ)) :=
  screenedInverse 1 (b.time i) zero_lt_one (b.time_positive i) (b.U i m r)

def Initial (i : Cutoff) : Prop :=
  ∀ m ∈ Set.Icc (b.ends i).1 (b.ends i).2, ∀ r : C(UnitTorus, ℂ),
    IsDomainInverse (b.A i m r) (b.R i m r) ∧
    ∀ f : UnitTorusDomain, (3/4) * (b.time i)⁻¹ * ‖(f:UnitTorusL2)‖^2 ≤
      (⟪(f:UnitTorusL2), b.A i m r f⟫_ℂ).re

theorem initial {u : ℝ} : ∀ᶠ i in Cutoff.approach u, b.Initial i := by
  have ht : Tendsto (fun i => b.c^2*b.M*i.variance) (Cutoff.approach u) (𝓝 0) := by
    simpa using Cutoff.variance_zero.const_mul (b.c^2*b.M)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with i hi
  intro m hm r
  have hr := b.ratio_pos i
  have hs := pow_le_pow_left₀ hr.le (b.ratio_le i) 2
  have hL := (mul_le_mul_of_nonneg_left hs b.pos.2.2.1).trans b.localSize
  have he : |m-1| ≤ b.offset i := by
    change 1-b.offset i ≤ m ∧ m ≤ 1+b.offset i at hm
    rw [abs_le]
    constructor <;> linarith [hm.1,hm.2]
  have hC : |m-1| * (b.ratio i * i.ε)^2 ≤ 1/8 := by
    calc
      _ ≤ b.offset i * (b.ratio i * i.ε)^2 :=
        mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = b.ratio i^2*b.M*i.variance := by
        have hε := i.positive
        unfold offset
        field_simp
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs b.pos.2.1.le)
        i.variance_pos.le).trans hi
  exact ⟨microscopic_initial_inverse zero_lt_one b.pos.2.2.1 i.positive hr hL hC i.strength r,
    microscopic_initial_gap zero_lt_one b.pos.2.2.1 i.positive hr hL hC i.strength r⟩
end Critical.MassBox
