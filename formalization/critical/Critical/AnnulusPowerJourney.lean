import Critical.AnnulusPowerCycle

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highJourneyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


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




def mill16 (o : Optic Z β) (q : Plan β) (K C : ℝ) :=
  (2 + (1+6*o.C)*(1+chargeD16 o q C K)) *
    Real.exp (turnover16 o (feeFactor q*q.setup.M+K) C * 8)

theorem mill16_nn (o : Optic Z β) (q : Plan β) (K C : ℝ) :
    0 ≤ mill16 o q K C := by
  have hc := o.hc
  have hd := chargeD16_nn o q C K
  unfold mill16
  positivity

theorem steps16_bound {U : ℕ → ℝ} (h : ∀ i, 0 ≤ U i)
    (ht : 0 ≤ T) (hu : ∀ i, U (i+1) ≤ (1+T*fade16 i)*U i) (n : ℕ) :
    U n ≤ U 0 * Real.exp (T*8) := by
  have hh (k : ℕ) : U k ≤ U 0 * Real.exp (T*∑ i ∈ Finset.range k, fade16 i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add,Real.exp_add,←mul_assoc,mul_comm _ (Real.exp (T*fade16 k))]
      exact (hu k).trans (mul_le_mul ((add_comm _ _).trans_le (Real.add_one_le_exp _))
        ih (h _) (Real.exp_pos _).le)
  exact (hh n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (fade16_sum n) ht)) (h _))

theorem march16 (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain) (b : Bare a z K)
    (hl : loss q (ticks a) ≤ 1/2) (hu : ‖v.val‖ ≤ C*Real.exp t^2)
    (hv : ‖(a.pre j).A z v‖ ≤ C) (hs : a.τ ≤ stage t i) (hs' : width t i^2 ≤ 64*a.τ)
    (l : ℕ) :
    mass16 (reads hG v t (i+l)) ≤
      (mill16 o q K C)^16 * (Real.exp t^4 + mass16 (reads hG v t i)) := by
  let Y := Real.exp t^4 + mass16 (reads hG v t i)
  have hy : 0 < Y := add_pos_of_pos_of_nonneg (by positivity) (mass16_nn _)
  let U := Y ^ ((16:ℝ)⁻¹)
  have hU : 0 ≤ U := Real.rpow_nonneg hy.le _
  have hx : U^16 = Y := by
    unfold U
    rw [← Real.rpow_mul_natCast hy.le]
    norm_num
  have hY : Real.exp t^4 ≤ U^16 := by rw [hx];exact le_add_of_nonneg_right (mass16_nn _)
  have he : surface16 (reads hG v t i) ≤ U := by
    refine le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) hU ?_
    rw [surface16_pow,hx]
    exact le_add_of_nonneg_left (by positivity)
  have hd := power16_linear (chargeD16_nn o q C K) hU
    ((lastD16 o h v b hl hu hv hs hs').trans_eq (by rw [hx]))
  have hi : amplitude16 o hG v t U i ≤
      (2 + (1+6*o.C)*(1+chargeD16 o q C K)) * U := by
    have hc := o.hc
    unfold amplitude16 carried16
    linarith only [he,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1+6*o.C)]
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hK := feeFactor_pos q
  have hM := q.setup.nonneg
  have hh := steps16_bound (U:=fun m => amplitude16 o hG v t U (i+m))
    (fun m => amplitude16_nn o hG v _ hU)
    (turnover16_nn o (by positivity : 0 ≤ feeFactor q*q.setup.M+K) C)
    (cycle16 o h v b hv hU hY hs') l
  have h₂ : surface16 (reads hG v t (i+l)) ≤ mill16 o q K C * U := by
    refine (carried16_base o hU (surface16_nn _) (cost16_nn _ _ _)).2.1.trans
      (hh.trans ((mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans_eq ?_))
    unfold mill16
    ring
  exact (surface16_pow _).symm.trans_le ((pow_le_pow_left₀ (surface16_nn _) h₂ 16).trans_eq
    (by rw [mul_pow,hx]))

end Critical.Shield.Spatial.Quartic
