import PaperAlignment.PowerBoundary

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenFrontFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




theorem full_costEven (h : Channel a W₀ j w M hG) (b : Bare a z K)
    (u : UnitTorusDomain) (s κ : ℝ) :
    costEven eP s κ ((matrixHeat G hG).D u) ≤
      costEven eP s κ ((a.pre j).A z u) + (feeFactor q*q.setup.M+K)*costEven eP s κ u/a.τ := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hM := q.setup.nonneg
  have hc := costEven_nn eP s κ u
  have he : costEven eP s κ ((a.pre j).A z u - (a.pre 0).A z u) ≤
      feeFactor q*(q.setup.M*costEven eP s κ u)/a.τ := by
    refine costEven_interval eP a.r (fun l => (a.pre l).A z u) h.bound (Nat.zero_le _)
      ht (by positivity) (fun l _ hl => a.r.first _ (hl.trans_le h.bound)) ?_
    intro l _ _
    rw [single h.base h.plan]
    exact (costEven_far eP (a.r.pos _) h.plan.pos hM _ ((sheet W₀ a (ticks a) l).range z) _).trans_eq
      (by ring)
  have hs : costEven eP s κ ((a.pre 0).V z u) ≤ K/a.τ*costEven eP s κ u := by
    rw [costEven,costEven,←surfaceEven_scale eP (W_cts _ _ _) (by positivity : 0 ≤ K / a.τ)]
    exact surfaceEven_mono eP (continuous_const.mul (W_cts _ _ _)) (fun _ => W_nn _ _ _ _)
      (fun x => b.weight_seed x _ _ _)
  have hf : (matrixHeat G hG).D u = (a.pre 0).A z u - (a.pre 0).V z u := by
    rw [Sample.apply,h.base,h.symbol,add_sub_cancel_right]
  have h₁ := costEven_sub eP s κ ((a.pre j).A z u) ((a.pre j).A z u - (a.pre 0).A z u)
  rw [sub_sub_cancel] at h₁
  rw [hf]
  exact (costEven_sub eP _ _ _ _).trans ((add_le_add (h₁.trans (add_le_add le_rfl he)) hs).trans_eq
    (by ring))


def starterEven (o : Optic Z β) (C : ℝ) :=
  resolutionEven eP o C + volumeFee o.ξ o.hi*C^(order eP)

theorem starterEven_nn (o : Optic Z β) (C : ℝ) : 0 ≤ starterEven eP o C :=
  add_nonneg (resolutionEven_nn eP _ _) (mul_nonneg (volumeFee_pos _ _).le ((order_even eP).pow_nonneg _))

theorem at_startEven (o : Optic Z β) (hs : Small s) (h : w^2 ≤ s^2)
    (hu : ‖u‖ ≤ C*w^2) :
    (costEven eP s o.ξ u/s^2)^(order eP) ≤ volumeFee o.ξ o.hi*C^(order eP)*w^4 := by
  have hw := hs.pos
  have hC := (order_even eP).pow_nonneg C
  have hb := volumeFee_pos _ o.hi
  rw [div_pow,div_le_iff₀ (by positivity)]
  have he := (bounded_dataEven eP hs o.hi u).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hu (order eP)) (by positivity))
  have hl := pow_le_pow_left₀ (sq_nonneg _) h (2*(eP+1))
  have hh := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ volumeFee o.ξ o.hi*C^(order eP)*s^4*w^4)
  rw [mul_pow,show order eP = 2*(eP+1)+2 by unfold order;omega,pow_add (w^2)] at he
  rw [show order eP = 2*(eP+1)+2 by unfold order;omega,pow_add (s^2)]
  rw [show order eP = 2*(eP+1)+2 by unfold order;omega] at hh
  linarith only [he,hh]

theorem last_costEven (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) :
    (costEven eP (width t i) o.ξ v / (width t i)^2)^(order eP) ≤
      starterEven eP o C * (Real.exp t^4 + massP (order eP) (reads hG v t i)) := by
  have hC := (order_even eP).pow_nonneg C
  have hw := massEven_nn eP (reads hG v t i)
  have hc := volumeFee_pos _ o.hi
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i
    have hr := h.small.shrink (width_pos t 0) (width_le t 0)
    have hm : Real.exp t^2 ≤ width t 0 ^ 2 := by rw [width_sq,stage_top]; nlinarith
    exact (at_startEven eP o hr hm hu).trans (mul_le_mul
      (le_add_of_nonneg_left (resolutionEven_nn eP _ _)) (le_add_of_nonneg_right hw)
        (by positivity) (starterEven_nn eP _ _))
  exact (resolve_costEven eP o h v hl hv hi hs).trans (mul_le_mul
    (le_add_of_nonneg_right (by positivity : 0 ≤ volumeFee o.ξ o.hi*C^(order eP)))
    (add_le_add (by simpa only [← pow_mul] using
      pow_le_pow_left₀ (sq_nonneg _) (upper_width t hi) 2) le_rfl)
    (add_nonneg (by positivity) hw) (starterEven_nn eP o C))


def chargeDEven (o : Optic Z β) (q : Plan β) (C K : ℝ) :=
  pairFeeEven eP 1 (64*(feeFactor q*q.setup.M+K))
    (16*(volumeFee o.ξ o.hi*C^(order eP))) (starterEven eP o C)

theorem chargeDEven_nn (o : Optic Z β) (q : Plan β) (C K : ℝ) : 0 ≤ chargeDEven eP o q C K :=
  pairFeeEven_nn eP _ _ (by have := volumeFee_pos _ o.hi; have hC := (order_even eP).pow_nonneg C; positivity) (starterEven_nn eP _ _)

theorem lastDEven (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) (hs' : width t i^2 ≤ 64*a.τ) :
    (costEven eP (width t i) o.ξ ((matrixHeat G hG).D v))^(order eP) ≤
      chargeDEven eP o q C K * (Real.exp t^4 + massP (order eP) (reads hG v t i)) := by
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have hC := (order_even eP).pow_nonneg C
  have hc := last_costEven eP o h v hl hu hv hs
  have hh : costEven eP (width t i) o.ξ ((a.pre j).A z v)^(order eP) ≤
      16*(volumeFee o.ξ o.hi*C^(order eP))*(Real.exp t^4+massP (order eP) (reads hG v t i)) := by
    have := volumeFee_pos _ o.hi
    refine (domain_feeEven eP hr o.hi (width_le t i) hv).trans ?_
    have he := mul_le_mul_of_nonneg_left (massEven_nn eP (reads hG v t i))
      (by positivity : 0 ≤ volumeFee o.ξ o.hi*C^(order eP))
    linarith only [he]
  refine pair_boundEven eP (costEven_nn eP _ _ _) ?_ hh hc
  rw [one_mul]
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hf := feeFactor_pos q
  have hw := hr.pos
  have hm := q.setup.nonneg
  have hx := costEven_nn eP (width t i) o.ξ v
  refine (full_costEven eP h b v (width t i) o.ξ).trans (add_le_add le_rfl ?_)
  rw [←mul_div_assoc,div_le_div_iff₀ ht (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs'
    (by positivity : 0 ≤ (feeFactor q*q.setup.M+K)*costEven eP (width t i) o.ξ v)).trans_eq (by ring)


end Critical.Shield.Spatial.Quartic
