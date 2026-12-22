import Critical.ModulationTests
import Critical.ModulationPrice
import Critical.ModulationScreen
import Critical.ModulationRate
import Critical.ModulationCosine

/-! Initial kinetic error at the actual frozen observation. All
directions share a single threshold in the logarithmic cutoff. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance modPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modPhysicalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

open Charge
open Trajectory (probeValue)

theorem physical_kinetic (B L J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) {x K M δ : ℝ},
      |x| ≤ 2*β/1000 → (∀ j < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 j) →
      |p.c-1| ≤ J*p.g^2/p.i.ε^2 → 1 ≤ M → M ≤ N → 1 ≤ K → 0 < δ → δ ≤ 1/100 →
      let y := m.physicalContact W φ q p r h u ht hp hd
      p.i.ε^2 ≤ y.S → y.S^2/p.i.ε^4 ≤ N^(1/8:ℝ) →
      ∀ l j, |cosine (Seed.product P) (probeValue (remainder φ (Seed.copy W 0) p.i y p.g p.c))
        l j| < p.g^2*(K*M^(-δ))/4096/2 := by
  let V := waveFactor φ
  let D := doubleFactor φ
  let F := screenFactor q L B
  have hV : 0 ≤ V := by unfold V waveFactor; positivity
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) hV
  filter_upwards [m.physical_checks W φ q B L,kinetic_rate (Modulation.fee V D J*F^9)]
    with N tests rate
  intro p r h ht hp hd u x K M δ hx hr hm hM hM' hk hd₁ hd₂ y hu hx' l j
  let t := y.S
  let w := t/p.i.ε^2
  let A := amplitudeSq p.i t p.g
  have ht' : 0 < t := y.positive
  have hh : 1 ≤ w := (one_le_div (sq_pos_of_pos p.i.positive)).mpr hu
  have he : w^2 = y.S^2/p.i.ε^4 := by unfold w t; ring
  have ha : A = p.g^2*w^2 := by unfold A amplitudeSq w;ring
  have hA : 0 ≤ A := ha.symm ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : |p.c-1| ≤ J*A/t := (le_div_iff₀ ht').mpr
    ((mul_comm _ _).trans_le (point_scale p hu hj hm).2)
  obtain ⟨hu',hT⟩ := tests p r h ht hp hd u hx hr hu hx'
  obtain ⟨_,hF,_,_⟩ := screen_factor q p h.hl h.hb hu
  have hf : 1 ≤ F*w := le_trans (by norm_num : (1:ℝ) ≤ 1024) hF
  have h₀ : 0 ≤ q.setup.potential/micro (L+1) B p.i :=
    div_nonneg q.setup.bound (micro_pos h.hl h.hb _).le
  have hw := Difference.direction_bound l j
  have hs := contact_cosine φ (Seed.copy W 0) p.i y l j (matrixCube_of_upper p.symm p.cube)
    rfl h₀ (m.reached_uniform W φ q p r h ht hp u.stop)
    (hT _ hw) (hT _ (negative_small _ hw)) (Real.sqrt_nonneg _) hc
    (m.reached_screen W φ q p r h ht hp hd u (hM.trans hM') hu hx' _ hw)
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hf) 9)) ht'.le)
  refine hs.trans_lt (div_lt_div_of_pos_right
    ((full_bound ht' hA hu' hf hV hD hj).trans_lt ?_) (by norm_num))
  have hz := rate (sq_pos_of_pos p.g_positive) (point_rates p).2 hh (he.trans_le hx')
    hM hM' hk hd₁ hd₂
  rw [ha,mul_pow]
  exact lt_of_eq_of_lt (by ring) hz

end Critical.Shield.Method
