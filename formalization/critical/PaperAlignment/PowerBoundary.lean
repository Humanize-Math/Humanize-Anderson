import PaperAlignment.PowerRemote
import PaperAlignment.PowerOpening

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenBoundaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




def pairFeeEven (a b C D : ℝ) := 2^(order eP)*a^(order eP)*C + 2^(order eP)*b^(order eP)*D

theorem pairFeeEven_nn (a b : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) : 0 ≤ pairFeeEven eP a b C D :=
  by
    have hu := (order_even eP).pow_nonneg a
    have hv := (order_even eP).pow_nonneg b
    unfold pairFeeEven
    positivity

theorem pair_boundEven {u v R r p q : ℝ} (hr : 0 ≤ r) (h : r ≤ p*u+q*v)
    (hu : u^(order eP) ≤ C*R) (hv : v^(order eP) ≤ D*R) : r^(order eP) ≤ pairFeeEven eP p q C D * R := by
  refine (pow_le_pow_left₀ hr h (order eP)).trans ((sumEven eP _ _).trans ?_)
  rw [mul_pow,mul_pow,←mul_assoc,←mul_assoc (2^(order eP))]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (mul_nonneg (by positivity) ((order_even eP).pow_nonneg _) : 0 ≤ 2^(order eP)*p^(order eP)))
    (mul_le_mul_of_nonneg_left hv (mul_nonneg (by positivity) ((order_even eP).pow_nonneg _) : 0 ≤ 2^(order eP)*q^(order eP)))).trans_eq (by unfold pairFeeEven; ring)

def resolutionEven (o : Optic Z β) (C : ℝ) :=
  pairFeeEven eP (2*(6*o.C/β)) (2*(2/β)) ((volumeFee o.ξ o.hi)^(eP+2)) (volumeFee o.ξ o.hi*C^(order eP))

theorem resolutionEven_nn (o : Optic Z β) (C : ℝ) : 0 ≤ resolutionEven eP o C :=
  pairFeeEven_nn eP _ _ (pow_nonneg (volumeFee_pos _ _).le _) (mul_nonneg (volumeFee_pos _ _).le ((order_even eP).pow_nonneg _))

theorem resolve_costEven (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain)
    (hl : loss q (ticks a) ≤ 1/2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hi : 1 ≤ i) (hs : a.τ ≤ stage t i) :
    (costEven eP (width t i) o.ξ v / (width t i)^2)^(order eP) ≤
      resolutionEven eP o C * ((width t i)^4 + massP (order eP) (reads hG v t i)) := by
  have hx := volumeFee_pos o.ξ o.hi
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have he : a.τ ≤ width t i ^ 2 := by rw [width_sq]; linarith only [hs,stage_pos t i]
  have hw := upper_width t hi
  have hp := costEven_recovered eP (z:=z) o h hr he hw v hl
  rw [← readL2 h v i,mul_add,←mul_assoc,←mul_assoc 2] at hp
  refine pair_boundEven eP (div_nonneg (costEven_nn eP _ _ _) (sq_nonneg _)) hp ?_ ?_
  · exact (free_costEven eP hr o.hi (reads hG v t i)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  · exact (domain_feeEven eP hr o.hi le_rfl hv).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (massEven_nn eP _))
        (mul_nonneg (volumeFee_pos _ _).le ((order_even eP).pow_nonneg _)))




def allowanceEven (w δ m : ℝ) : ℝ := w^4+δ^(order eP)*(w^4+m)

theorem behind_boundEven (h : Channel a W₀ j w M hG)
    (hs : Small s) (hk : 0 < κ) (hw : s ≤ r) (v : UnitTorusDomain)
    (hv : ‖(a.pre j).A z v‖ ≤ C) {R : ℝ} (hR : 0 ≤ R)
    (hu : (costEven eP s κ v/s^2)^(order eP) ≤ D*(r^4+R)) :
    costEven eP s κ (behind a j s z v)^(order eP) ≤
      pairFeeEven eP 1 1 (volumeFee κ hk * C^(order eP)) D * allowanceEven eP r (leak q (ticks a)) R := by
  have hL := (order_even eP).pow_nonneg (leak q (ticks a))
  unfold allowanceEven
  have hh := behind_costEven eP (z := z) (κ:=κ) h hs.pos v
  refine pair_boundEven eP (u:=costEven eP s κ ((a.pre j).A z v)) (v:=leak q (ticks a) * (costEven eP s κ v/s^2))
    (costEven_nn eP _ _ _) (by simpa only [one_mul] using hh) ?_ ?_
  · exact (domain_feeEven eP hs hk hw hv).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (mul_nonneg (volumeFee_pos _ hk).le ((order_even eP).pow_nonneg _)))
  · have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (((order_even eP).pow_nonneg _ : 0 ≤ (costEven eP s κ v/s^2)^(order eP)).trans hu)
      (by have := hs.pos.trans_le hw; positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ leak q (ticks a)^(order eP))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hD




def coatingEven (κ B δ : ℝ) := (1+B/tax κ)^(order eP) * δ

theorem coatingEven_nn (κ B : ℝ) (hD : 0 ≤ D) : 0 ≤ coatingEven eP κ B D :=
  mul_nonneg ((order_even eP).pow_nonneg _) hD

theorem coat_feeEven {R : ℝ}
    (hj : surfaceEven eP (jacket s κ A u) ≤ (1+B/tax κ) * costEven eP s κ u)
    (hu : costEven eP s κ u^(order eP) ≤ D*R) :
    surfaceEven eP (jacket s κ A u)^(order eP) ≤ coatingEven eP κ B D * R := by
  refine (pow_le_pow_left₀ (surfaceEven_nonneg eP _) hj (order eP)).trans ?_
  rw [mul_pow,coatingEven,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu ((order_even eP).pow_nonneg _)

theorem shifted_costEven (o : Optic Z β)
    (hs : Small (stepRadius t i)) (hr : Small (width t i))
    {R : ℝ} (hu : (costEven eP (width t i) o.ξ u/(width t i)^2)^(order eP) ≤ D*R) :
    (costEven eP (stepRadius t i) o.κ u/(stepRadius t i)^2)^(order eP) ≤ (3*Real.exp o.ξ)^(order eP)*D*R := by
  have hc := costEven_shift eP hs hr (spread t i).1 (spread t i).2.1 o.hi o.hk
    (by linarith only [o.half,o.slow,o.hk]) u
  refine (pow_le_pow_left₀ (div_nonneg (costEven_nn eP _ _ _) (sq_nonneg _)) hc (order eP)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem extra_feeEven (o : Optic (Space Ω) β)
    (a : Course (Space Ω) m) (j : ℕ) (z : Space Ω) (v : UnitTorusDomain) (i : ℕ) {R : ℝ}
    (h₁ : surfaceEven eP (jacket (width t i) o.ξ (slope o t i) (behind a j (width t i) z v))^(order eP) ≤ C*R)
    (h₂ : surfaceEven eP (jacket (stepRadius t i) o.κ (slope o t i) (behind a j (stepRadius t i) z v))^(order eP) ≤ D*R) :
    surfaceEven eP (extra o a j t z v i)^(order eP) ≤ pairFeeEven eP (expenseR o q) (expenseS o) C D * R := by
  apply pair_boundEven eP (surfaceEven_nonneg eP _) _ h₁ h₂
  rw [← surfaceEven_scale eP (jacket_cts _ _ _ _) (expenseR_nn _ _),
    ← surfaceEven_scale eP (jacket_cts _ _ _ _) (expenseS_nn _ q.beta)]
  exact surfaceEven_add eP (continuous_const.mul (jacket_cts _ _ _ _))
    (continuous_const.mul (jacket_cts _ _ _ _))




theorem extra_budgetEven (o : Optic (Space Ω) β) (q : Plan β) (C : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j i : ℕ} {t M : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG → ∀ v : UnitTorusDomain,
      loss q (ticks a) ≤ 1/2 → ‖(a.pre j).A z v‖ ≤ C → 1 ≤ i → a.τ ≤ stage t i →
      surfaceEven eP (extra o a j t z v i)^(order eP) ≤ B*allowanceEven eP (width t i) (leak q (ticks a))
        (massP (order eP) (reads hG v t i)) := by
  obtain ⟨B,hB,hb⟩ := jacketsEven eP o
  let c := coatingEven eP o.ξ B (pairFeeEven eP 1 1 (volumeFee o.ξ o.hi*C^(order eP)) (resolutionEven eP o C))
  let d := coatingEven eP o.κ B (pairFeeEven eP 1 1 (volumeFee o.κ o.hk*C^(order eP))
    ((3*Real.exp o.ξ)^(order eP)*resolutionEven eP o C))
  refine ⟨pairFeeEven eP (expenseR o q) (expenseS o) c d,
    pairFeeEven_nn eP _ _ (coatingEven_nn eP _ _ (pairFeeEven_nn eP _ _
      (mul_nonneg (volumeFee_pos _ _).le ((order_even eP).pow_nonneg _)) (resolutionEven_nn eP _ _)))
      (coatingEven_nn eP _ _ (pairFeeEven_nn eP _ _ (mul_nonneg (volumeFee_pos _ _).le ((order_even eP).pow_nonneg _))
        (mul_nonneg (by positivity) (resolutionEven_nn eP _ _)))),?_⟩
  intro m a j i t M G hG z h v hl hv hi hs
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have he := step_small h i
  have hh := resolve_costEven eP o h v hl hv hi hs
  have hc := shifted_costEven eP o he hr hh
  exact extra_feeEven eP o a j z v i
    (coat_feeEven eP (hb (spread t i).1 _ _) (behind_boundEven eP h hr o.hi le_rfl v hv (massEven_nn eP _) hh))
    (coat_feeEven eP (hb (le_refl _) _ _)
      (behind_boundEven eP h he o.hk (spread t i).1 v hv (massEven_nn eP _) hc))


end Critical.Shield.Spatial.Quartic
