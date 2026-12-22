import PaperAlignment.PowerCycle
import PaperAlignment.PowerMoments

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenArrivalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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






def millEven (o : Optic Z β) (q : Plan β) (K C : ℝ) :=
  (2 + (1+6*o.C)*(1+chargeDEven eP o q C K)) *
    Real.exp (turnoverEven eP o (feeFactor q*q.setup.M+K) C * allowanceWidth eP)

theorem millEven_nn (o : Optic Z β) (q : Plan β) (K C : ℝ) :
    0 ≤ millEven eP o q K C := by
  have hc := o.hc
  have hd := chargeDEven_nn eP o q C K
  unfold millEven
  positivity

theorem stepsEven_bound {U : ℕ → ℝ} (h : ∀ i, 0 ≤ U i)
    (ht : 0 ≤ T) (hu : ∀ i, U (i+1) ≤ (1+T*fadeEven eP i)*U i) (n : ℕ) :
    U n ≤ U 0 * Real.exp (T*allowanceWidth eP) := by
  have hh (k : ℕ) : U k ≤ U 0 * Real.exp (T*∑ i ∈ Finset.range k, fadeEven eP i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add,Real.exp_add,←mul_assoc,mul_comm _ (Real.exp (T*fadeEven eP k))]
      exact (hu k).trans (mul_le_mul ((add_comm _ _).trans_le (Real.add_one_le_exp _))
        ih (h _) (Real.exp_pos _).le)
  exact (hh n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (fadeEven_sum eP n) ht)) (h _))

theorem marchEven (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) (hs' : width t i^2 ≤ 64*a.τ)
    (l : ℕ) :
    massP (order eP) (reads hG v t (i+l)) ≤
      (millEven eP o q K C)^(order eP) * (Real.exp t^4 + massP (order eP) (reads hG v t i)) := by
  let Y := Real.exp t^4 + massP (order eP) (reads hG v t i)
  have hy : 0 < Y := add_pos_of_pos_of_nonneg (by positivity) (massEven_nn eP _)
  let U := Y ^ (((order eP):ℝ)⁻¹)
  have hU : 0 ≤ U := Real.rpow_nonneg hy.le _
  have hx : U^(order eP) = Y := by
    unfold U
    rw [← Real.rpow_mul_natCast hy.le]
    rw [inv_mul_cancel₀ (by exact_mod_cast (order_pos eP).ne' : ((order eP):ℝ) ≠ 0),Real.rpow_one]
  have hY : Real.exp t^4 ≤ U^(order eP) := by rw [hx];exact le_add_of_nonneg_right (massEven_nn eP _)
  have he : fieldEven eP (reads hG v t i) ≤ U := by
    refine le_of_pow_le_pow_left₀ ((order_pos eP).ne') hU ?_
    rw [fieldEven_pow,hx]
    exact le_add_of_nonneg_left (by positivity)
  have hd := powerEven_linear eP (chargeDEven_nn eP o q C K) hU
    ((lastDEven eP o h v b hl hu hv hs hs').trans_eq (by rw [hx]))
  have hi : amplitudeEven eP o hG v t U i ≤
      (2 + (1+6*o.C)*(1+chargeDEven eP o q C K)) * U := by
    have hc := o.hc
    unfold amplitudeEven carried16
    linarith only [he,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1+6*o.C)]
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hK := feeFactor_pos q
  have hM := q.setup.nonneg
  have hh := stepsEven_bound eP (U:=fun m => amplitudeEven eP o hG v t U (i+m))
    (fun m => amplitudeEven_nn eP o hG v _ hU)
    (turnoverEven_nn eP o (by positivity : 0 ≤ feeFactor q*q.setup.M+K) C)
    (cycleEven eP o h v b hv hU hY hs') l
  have h₂ : fieldEven eP (reads hG v t (i+l)) ≤ millEven eP o q K C * U := by
    refine (carriedEven_base eP o hU (fieldEven_nn eP _) (costEven_nn eP _ _ _)).2.1.trans
      (hh.trans ((mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans_eq ?_))
    unfold millEven
    ring
  exact (fieldEven_pow eP _).symm.trans_le ((pow_le_pow_left₀ (fieldEven_nn eP _) h₂ (order eP)).trans_eq
    (by rw [mul_pow,hx]))

theorem arriveEven (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) (hs' : width t i^2 ≤ 64*a.τ) :
    MassPower v (order eP) ((millEven eP o q K C)^(order eP) * (Real.exp t^4 + massP (order eP) (reads hG v t i))) :=
  Powers.mass_limit (order eP) (U:=fun n => reads hG v t (i+n)) (lights16 hG v t i)
    (by have hm := millEven_nn eP o q K C;have := massEven_nn eP (reads hG v t i); positivity) (marchEven eP o h v b hl hu hv hs hs')

theorem arrivalEven (o : Optic (Space Ω) β) (q : Plan β) (C K : ℝ)
    {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j i : ℕ} {t : ℝ} {G : KineticMatrix}
      {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG → ∀ v : UnitTorusDomain, Bare a z K →
      loss q (ticks a) ≤ 1/2 →
      ‖v.val‖ ≤ C*Real.exp t^2 → ‖(a.pre j).A z v‖ ≤ C →
      a.τ ≤ stage t i → width t i^2 ≤ 64*a.τ →
      massP (order eP) (reads hG v t i) ≤ M^(χ/2)*(Real.exp t)^4 →
      MassPower v (order eP) (M^χ*(Real.exp t)^4) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hχ)).eventually
      (eventually_ge_atTop (2*millEven eP o q K C ^(order eP)))] with M hm hk
  intro m a j i t G hG z h v b hl hu hv hs hs' hf
  have hp := zero_lt_one.trans_le hm
  have hw := Real.one_le_rpow hm (half_pos hχ).le
  have hm₀ := millEven_nn eP o q K C
  have hh := arriveEven eP o h v b hl hu hv hs hs'
  refine ⟨hh.1,hh.2.trans ?_⟩
  calc
    _ ≤ millEven eP o q K C ^(order eP) * (M^(χ/2)*(Real.exp t)^4 + M^(χ/2)*(Real.exp t)^4) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by positivity) hw) hf)
        (by positivity)
    _ = (2*millEven eP o q K C ^(order eP))*M^(χ/2)*(Real.exp t)^4 := by ring
    _ ≤ M^(χ/2)*M^(χ/2)*(Real.exp t)^4 := by gcongr
    _ = _ := by rw [← Real.rpow_add hp,add_halves]

end Critical.Shield.Spatial.Quartic


