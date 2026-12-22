import Critical.SpatialRestartFourthCollapse

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticreceiptFeeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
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


variable {H b : ℝ}

def receiptFee (o : Optic Z β) (C R B ξ : ℝ) (q : Plan β) :=
  factor (Real.exp (priceFactor o q ξ)) B C (volumeFee o.ξ o.hi) R

theorem receipt (o : Optic (Space Ω) β)
    (h : Channel a W₀ j (Real.exp t) M hG) (v : UnitTorusDomain)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 ≤ r)
    (ht : mass (reads hG v t 2) ≤ r*Real.exp t^4)
    (hv : ∀ i < n, ∀ x, bare o hG v t i x ^ 4 ≤ C/(stepRadius t i)^4 *
      weighted (slope o t i) x (reads hG v t (i+1)) 4)
    (he : ∀ i < n, 1 ≤ i → four (extra o a j t z v i)^4 ≤
      B*allowance (Real.exp t) (leak q (ticks a)) (mass (reads hG v t i)))
    (hs : ∀ i ≤ n, a.τ ≤ stage t i) (hl : leak q (ticks a) ≤ 1)
    (hg : Growth (bare o hG v t) (extra o a j t z v) n b H)
    (hb : 0 ≤ b) (hL : Real.exp (b*k+H) ≤ L) (h₁ : 1 ≤ L)
    (hd : 0 < d) (hu : d ≤ 1) (hK : 0 ≤ K)
    (hP : Prices o t n k (payment o a W₀ j t d ξ z) K) (hi : i < n) :
    mass (diff (reads hG v t) i) ≤
      receiptFee o C r B ξ q * (L*((k:ℝ)+1))^4 *
        basis (Real.exp t) (leak q (ticks a)) K (mass (reads hG v t (i+1))) := by
  have hw := (volumeFee_pos _ o.hi).le
  have hk : 1 ≤ (k:ℝ)+1 := by simp
  by_cases hi' : 1 ≤ i
  · have hm : Monotone (fun i => mass (reads hG v t i)) :=
      fun _ _ hle => read_mono _ _ _ hle
    have h₃ (l : ℕ) (hl' : l ∈ Finset.Ico 1 (i+1)) :
        four (extra o a j t z v l)^4 ≤ B*allowance (Real.exp t) (leak q (ticks a))
          (mass (reads hG v t (i+1))) := by
      obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hl'
      exact (he l (by omega) hl).trans (mul_le_mul_of_nonneg_left
        (allowance_mono (hm hh.le)) hB)
    have h₄ (x : UnitTorus) : 0 ≤ payment o a W₀ j t d ξ z i x ∧
        payment o a W₀ j t d ξ z i x ≤ Real.exp (priceFactor o q ξ) := by
      obtain ⟨h₁,h₂⟩ := payment_price o h hd hu ξ z i x
      exact ⟨h₁,h₂.trans (sub_le_self _ zero_le_one)⟩
    have hh := hg.discount hb (bare_nn _ _ _ _) (extra_nn _ _ _ _ _ _)
      (extra_cts _ _ _ _ _ _) hi hi' hL h₁ (Real.one_le_exp_iff.mpr (price_nn _ _ _))
      h₄ (majorized o h z v i hi' (hs _ hi) hd hu ξ) hC hv hK hP hm h₃
    exact hh.trans (collapse (mass_nn _) hK (leak_nn _ _) hl hk hB hC hw hR ht _ _)
  have heq : i = 0 := by omega
  subst i
  refine (first_change _ _ _).trans ?_
  have h₃ := factor_small (Real.exp (priceFactor o q ξ)) hB hC hw hR
  have h₄ := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h₁ hk) (n:=4)
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 130)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul (h₃.trans (le_mul_of_one_le_right (factor_nn _ hB hC hw hR) h₄))
    (basis_start _ _ hK (mass_nn _)) (by positivity)
    (mul_nonneg (factor_nn _ hB hC hw hR) (by positivity))

end Critical.Shield.Spatial.Quartic
