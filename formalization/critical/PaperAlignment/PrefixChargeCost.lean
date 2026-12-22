import Critical.PairPrefixTail

/-! The last 21 log L units can be discarded at a cost o(1/L),
uniformly over the full mesh and over the side of observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {i j : ℕ} {u x y g A D : ℝ}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

theorem late_charge_cost (hA : 0 ≤ A) : ∀ᶠ N in atTop,
    ∀ {j : ℕ} {y x : ℝ}, (j:ℝ) ≤ A*N → y-x ≤ 21*Real.log N →
      N * (2*tiny N^760*(y-x)+j*tiny N^1800) ≤ (2+A)*tiny N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),PairHeat.log_cost] with N hn hl
  intro j y x hj hx
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  have hm := tiny_small hn
  have h₁ : 2*tiny N^760*(y-x) ≤ 2*(N⁻¹*tiny N) := by
    refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*tiny N^760)).trans ?_
    have he := pow_le_pow_of_le_one ht.le hm (by decide : (513:ℕ) ≤ 752)
    rw [pow_succ _ 512,tiny_512 hp] at he
    rw [show (760:ℕ) = 752+8 from rfl,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg ht.le 752),he,pow_nonneg ht.le 752]
  have h₂ : (j:ℝ)*tiny N^1800 ≤ A*(N⁻¹*tiny N) := by
    refine (mul_le_mul hj (pow_le_pow_of_le_one ht.le hm (by decide : (512+513:ℕ) ≤ 1800))
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add _ 512,pow_succ _ 512,tiny_512 hp,← mul_assoc,
      mul_assoc A N N⁻¹,mul_inv_cancel₀ hp.ne',mul_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le).trans_eq ?_
  rw [← add_mul,mul_left_comm N,← mul_assoc N,mul_inv_cancel₀ hp.ne',one_mul]

end Critical.Shield.Method
