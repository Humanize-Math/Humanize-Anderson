import Critical.SpatialRestartFourthEstimate

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticBalanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def toll (D L : ℝ) (k : ℕ) := D * (L*((k:ℝ)+1))^4

def outlayFee (D ε : ℝ) (n : ℕ) :=
  33000000*(1+n)*D/ε*Real.exp (66000000*ε*n)

theorem layer_balance (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (o : Optic (Space Ω) β) (q : Plan β) (C ξ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j k n : ℕ} {t M : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)} {z : Space Ω}
      {H b L d K ε : ℝ},
      Channel a W₀ j (Real.exp t) M hG → ∀ v : UnitTorusDomain,
      loss q (ticks a) ≤ 1/2 → leak q (ticks a) ≤ 1 → ‖v.val‖ ≤ C*Real.exp t^2 →
      ‖(a.pre j).A z v‖ ≤ C → (∀ i ≤ n, a.τ ≤ stage t i) →
      Growth (bare o hG v t) (extra o a j t z v) n b H →
      0 ≤ b → Real.exp (b*k+H) ≤ L → 1 ≤ L →
      0 < d → d ≤ 1 → 0 ≤ K → Prices o t n k (payment o a W₀ j t d ξ z) K →
      0 < ε → 33000000*ε ≤ 1/2 → 3*(Real.exp t)^2 ≤ ε →
      toll D L k * ((leak q (ticks a))^4+K) ≤ ε^2 →
      mass (reads hG v t n) ≤ outlayFee (toll D L k) ε n * Real.exp t^4 := by
  obtain ⟨R,hR,hr⟩ := extra_budget (W₀:=W₀) o q C
  obtain ⟨J,hJ,hj⟩ := envelope_energy o
  have hn := initialFee_nn o C
  have hw := (volumeFee_pos _ o.hi).le
  let D := receiptFee o J (initialFee o C) R ξ q
  have hD : 0 ≤ D := factor_nn _ hR hJ hw hn
  refine ⟨D,hD,?_⟩
  intro m a j k n t M G hG z H b L d K ε h v hl hℓ hv hu hs hg hb hL h₁ hd hd' hK hp hε he he' hfee
  have hr' := h.small.shrink (Real.exp_pos t) (by linarith only [Real.exp_pos t])
  have ht := read_top (hG:=hG) o hr' hv
  have hi : initialFee o C ≤ D :=
    (le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 130)).trans (factor_small _ hR hJ hw hn)
  have hc : initialFee o C ≤ toll D L k :=
    hi.trans (le_mul_of_one_le_right hD (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h₁ (by simp))))
  apply gronwall hG v hε he he' (hn.trans hc) hfee
  · exact (read_mono _ _ _ (by decide : 1 ≤ (2:ℕ))).trans
      (ht.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
  intro i hi'
  exact receipt o h v hJ hR hn ht (fun i _ => hj hG v (step_small h i))
    (fun i hi h₃ => hr h v hl hu h₃ (hs i hi.le)) hs hℓ hg hb hL h₁ hd hd' hK hp hi'

end Critical.Shield.Spatial.Quartic
