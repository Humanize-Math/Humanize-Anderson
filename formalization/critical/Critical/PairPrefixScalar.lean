import Critical.PairPrefixPath

/-! At a retained time far enough from the initial surface, the
unweighted second cumulant is bounded by the running variance plus
an error of order one over the ultraviolet length. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

local instance pairPrefixScalarProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (law P : Measure (Space Ω))

theorem old_pair_error {u : ℝ} (hn : 1 ≤ N) (hu : Real.log N ≤ u) :
    budget N * min (small N^11+small N^7*Real.exp (-u)) (small N^7/2) ≤ N⁻¹ := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  have hv := tiny_small hn
  have hk : 0 ≤ budget N := by
    have := margin_pos N
    unfold budget allowance
    positivity
  have hh : Real.exp (-u) ≤ N⁻¹ := by
    refine (Real.exp_le_exp.mpr (neg_le_neg hu)).trans_eq ?_
    rw [Real.exp_neg,Real.exp_log hp]
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans ?_
  rw [mul_add,← mul_assoc,PairHeat.powers hp,PairHeat.powers hp]
  change tiny N^752/2 + tiny N^496/2 * Real.exp (-u) ≤ N⁻¹
  have h₁ : tiny N^752 ≤ N⁻¹ :=
    (pow_le_pow_of_le_one ht.le hv (by decide : (512:ℕ) ≤ 752)).trans_eq (tiny_512 hp)
  have h₂ : tiny N^496 * Real.exp (-u) ≤ N⁻¹ :=
    (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ ht.le hv)).trans hh
  linarith only [h₁,h₂]

theorem pair_restore {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator} (h : Limited (fun _ : Fin 2 => V)) (x : ℝ) :
    loadAt μ V 2 x ≤ Force.cost 0 x (PairHeat.cleared μ V x) + PairHeat.charge μ V := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hb : 0 ≤ PairHeat.charge μ V := ProbabilityTheory.variance_nonneg _ _
  have hi := (PairHeat.cleared_cont μ h x).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := ((smear_cont (I := Fin 2) x).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)).const_mul (PairHeat.charge μ V)
  rw [pair_cost_zero]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_of_le_one_right hb (PairHeat.smear_budget x)))
  rw [← integral_const_mul,← integral_add hi hj]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hi.add hj) (.of_forall fun z => ?_)
  have hu := norm_sub_le (tensor (I := Fin 2) μ V x z - (PairHeat.charge μ V:ℂ)*smear x z)
    (-((PairHeat.charge μ V:ℂ)*smear x z))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hb] at hu
  exact hu

theorem retained_pair (ho : b.p.Origin W φ L B) (r : b.Retained) (hr : r.Bare)
    (hu : Real.log b.p.i.length ≤ r.logRadius (r.k+1)-r.logRadius 0)
    (hs : b.p.i.length*ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ ≤ scalarCeiling β) :
    loadAt μ₀ (courseField b.p r.k (cutPoint b)) 2 (cutPoint b) ≤
      (scalarCeiling β+1) / b.p.i.length := by
  have he : cutPoint b = r.logRadius (r.k+1) := r.log_last.symm
  have ht := right_mem_Icc.mpr (r.ordered _ le_rfl)
  rw [he,retained_field ho r le_rfl ht]
  refine (pair_restore μ₀ (PairHeat.limited (r.inputs ho le_rfl ht)) _).trans ?_
  have h₁ := (hr _ le_rfl _ ht).error.trans (old_pair_error ho.regular.large.le hu)
  have h₂ : r.profile r.k (r.logRadius (r.k+1)) ≤ scalarCeiling β / b.p.i.length := by
    rw [r.final_profile _ le_rfl,le_div_iff₀ b.p.i.length_pos,mul_comm]
    exact hs
  rw [add_div,one_div,add_comm _ b.p.i.length⁻¹]
  exact add_le_add h₁ h₂

theorem MeanControl.retained_pair_bound (h : MeanControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (scope : Course (Space Ω) m → Prop) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → CapPrefix W φ L B J rates b → ∀ r : b.Retained,
      Real.log N ≤ r.logRadius (r.k+1)-r.logRadius 0 →
      loadAt μ₀ (courseField b.p r.k (cutPoint b)) 2 (cutPoint b) ≤
        (scalarCeiling β+1)/N := by
  filter_upwards [h.retained_scalar hu hm hmv hb scope] with N hn
  intro b he hp r ht
  subst N
  obtain ⟨hr,hs⟩ := hn b rfl hp r
  exact retained_pair hp.record.origin r hr ht hs

end Critical.Shield.Method
