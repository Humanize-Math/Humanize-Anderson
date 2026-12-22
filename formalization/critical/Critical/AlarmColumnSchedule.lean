import Critical.AlarmColumnRate
import Critical.AlarmColumnJumps

/-! A linear number of insertions costs at most N⁻³. The exponent in
the resulting radial bound is chosen independently of the size of the
large spatial region used for splicing. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance colScheduleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


namespace Mass
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V U : Z → UnitTorusOperator}


structure ColumnStep (μ : Measure Z) (V U : Z → UnitTorusOperator) (x K E D α η : ℝ) : Prop where
  before : ColumnMix μ (evaluation μ U x) (K/Real.exp x^2) (E/Real.exp x^2) D α (Real.exp x)
  after : ColumnMix μ (evaluation μ V x) (K/Real.exp x^2) (E/Real.exp x^2) D α (Real.exp x)
  small : ∀ p, (∫ z, ‖evaluation μ V x z p - evaluation μ U x z p‖ ∂μ) ≤ η/Real.exp x^2

theorem ColumnStep.change {x K E D α η : ℝ} (h : ColumnStep μ V U x K E D α η)
    (hk : 1 ≤ K) (hα : 0 < α) (hη : 0 ≤ η) (hE : 0 ≤ E) :
    PointChange μ V U x (α/8) (columnCost K α D η E) :=
  ⟨columnCost_nonneg hη hE,
   h.after.pair_change h.before h.small (Real.exp_pos _) hk hα hη hE,
   h.after.cubic_change h.before h.small (Real.exp_pos _) hk hα hη hE⟩

theorem column_budget {C K E D α γ M : ℝ} (hc : 0 ≤ C)
    (hk : 1 ≤ K) (hE : 0 ≤ E) (hd : 0 < D) (hα : 0 < α) (hγ : α*D ≤ γ) (_hm : 0 ≤ M) :
    ∀ᶠ n : ℝ in atTop, ∀ k : ℕ, (k:ℝ) ≤ M*n →
      (k:ℝ) * ((C^2+12*C)*columnCost K α (D*n) (K*Real.exp (-(γ*n))) E) ≤ 1/n^3 := by
  let A := (C^2+12*C)*(8*K^2*(K+E))
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have ha : 0 ≤ A := by unfold A; positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) (α*D/2)
    (by positivity)).const_mul (M*A)
  simp only [mul_zero,Real.rpow_natCast] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (ge_mem_nhds zero_lt_one)]
    with n hn he
  intro k hkn
  rw [neg_mul] at he
  let a := Real.exp (-(α*D/2*n))
  have h₀ : 0 ≤ a := (Real.exp_pos _).le
  have h₁ : columnCost K α (D*n) (K*Real.exp (-(γ*n))) E ≤ 8*K^2*(K+E)*a := by
    rw [columnCost,mul_assoc K (Real.exp _) _,← Real.exp_add,show α*(D*n)/2 = α*D/2*n by ring,
      mul_assoc (8*K^2),add_mul (K:ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hγ hn.le])) hk') le_rfl) (by positivity)
  have h₂ : (C^2+12*C)*columnCost K α (D*n) (K*Real.exp (-(γ*n))) E ≤ A*a :=
    (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by unfold A; ring)
  refine (le_div_iff₀ (by positivity : 0 < n^3)).mpr ?_
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg k)).trans (mul_le_mul_of_nonneg_right hkn (by positivity)))
    (by positivity)).trans ?_
  exact (show M*n*(A*a)*n^3 = M*A*(n^4*Real.exp (-(α*D/2*n))) by unfold a; ring).le.trans he

end Mass

namespace Visit.Retained
variable (r : v.Retained)
local notation "N" => v.p.i.length

def MixedSteps (K E D α γ : ℝ) : Prop :=
  ∀ j < r.k, ColumnStep (law P : Measure (Space Ω))
    (r.field (j+1) (r.logRadius (j+1))) (r.field j (r.logRadius (j+1))) (r.logRadius (j+1))
    K E (D*N) α (K*Real.exp (-(γ*N)))

theorem column_schedule {K E D α γ : ℝ}
    (hk : 1 ≤ K) (hE : 0 ≤ E) (hd : 0 < D) (hα : 0 < α) (hγ : α*D ≤ γ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W φ L B → n = v.p.i.length → r.MixedSteps K E D α γ →
      (∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), |r.profile j x| ≤ 1) →
      (∑ l ∈ Finset.range r.k, r.pairCorrection l) ≤ 1/n^3 ∧
      (∑ l ∈ Finset.range r.k, r.cubicCorrection l) ≤ 1/n^3 := by
  obtain ⟨C,d⟩ := spatial_cost (show 0 < α/8 by positivity)
  filter_upwards [column_budget d.bound hk hE hd hα hγ q.setup.loss.pos.le] with n he
  intro scope v r h h₀ hs hf
  subst n
  let n := v.p.i.length
  have hk' : 0 ≤ K := zero_le_one.trans hk
  let A := columnCost K α (D*n) (K*Real.exp (-(γ*n))) E
  let u := (C^2+12*C)*A
  have hA : 0 ≤ A := columnCost_nonneg (by positivity) hE
  have ht (l : ℕ) (hl : l < r.k) : r.pairCorrection l ≤ u ∧ r.cubicCorrection l ≤ u := by
    have hc : r.Change l (α/8) A := (hs l hl).change hk hα (by positivity) hE
    have h₁ := r.jump_anchored h hl d hc (hf _ hl _ (r.outgoing hl)) (hf _ hl.le _ (r.incoming hl))
    exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right
      (by linarith only [sq_nonneg C,d.bound] : 2*C ≤ C^2+12*C) hA),h₁.2⟩
  have hb : ∑ _l ∈ Finset.range r.k, u ≤ 1/n^3 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact he _ ((Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left h.start.low q.setup.loss.pos.le)))
  exact ⟨(Finset.sum_le_sum (fun l hl => (ht l (Finset.mem_range.mp hl)).1)).trans hb,
    (Finset.sum_le_sum (fun l hl => (ht l (Finset.mem_range.mp hl)).2)).trans hb⟩

end Visit.Retained
end Critical.Shield.Alarm
