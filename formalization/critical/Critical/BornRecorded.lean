import Critical.BornPoint
import Critical.BornReading

/-! Initial readings at a recorded point after the scalar test.
The two remaining error tests are on the centered square and the ten
real cosine differences of the explicit resolvent remainder. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance bornReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance bornReadTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (probeValue centeredRead OperatorReading frozen_reading)

theorem physical_reading (B L J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) {x K M δ : ℝ},
      |x| ≤ 2*β/1000 → (∀ j < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 j) →
      |p.c-1| ≤ J*p.g^2/p.i.ε^2 → 1 ≤ M → M ≤ N → 1 ≤ K → 0 < δ → δ ≤ 1/100 →
      let y := m.physicalContact W φ q p r h u ht hp hd
      let F := probeValue (remainder φ (Seed.copy W 0) p.i y p.g p.c)
      ∀ (e : TwoLoop.Endpoint) (b : Trajectory.Body),
        b.1 = p.c → b.2.1 = p.g → e.q = p.g^2 → e.microscopicSquare = y.S →
        e.b₀ = ProbabilityTheory.variance (Alarm.Kernel.constant y.field) π₀ →
        |(y.mean (Seed.product P) 0 0).re+e.D/8*e.b₀| ≤ e.q*(K*M^(-δ))/6144 →
        (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂π₀) < e.q*(e.q*M^(-δ)/16384)^2 →
        (∀ l j, |cosine (Seed.product P) F l j| < e.q*(K*M^(-δ))/4096/2) →
        Window M (Real.exp (e.run.time 0 + e.L)) →
        (Real.exp (e.run.time 0 + e.L)^2)^2 ≤ M^(1/8:ℝ) →
        p.i.ε = Real.exp (-e.L) → matrixCube p.G (2/Real.sqrt M) →
        e.run.value 0 = Real.sqrt
          (Trajectory.Body.G b+measuredMatrix (Seed.product P) (probeValue y.field)).det/
          (d₀*e.b₀) → Nonempty (e.run.Observations K M δ) →
        OperatorReading φ (Seed.copy W 0) e b K M δ := by
  filter_upwards [m.physical_scalar W φ q B L J hj] with N hN
  intro p r h ht hp hd u x K M δ hx hr hm hM hM' hk hd₁ hd₂ y F e b h₁ h₂ hg hs hb hb' hv hc hw hu hi hQ he ho
  have ha : y.S = p.i.ε^2 * Real.exp (e.run.time 0+e.L)^2 := by
    rw [← hs,hi,← mul_pow,← Real.exp_add,show -e.L+(e.run.time 0+e.L)=e.run.time 0 by ring,
      sq,← Real.exp_add,← two_mul]
    rfl
  have h₀ : p.i.ε^2 ≤ y.S := by
    rw [ha]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hw.positive)
  have he' : y.S^2/p.i.ε^4 ≤ N^(1/8:ℝ) := by
    rw [ha,mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide,mul_div_cancel_left₀ _
      (pow_ne_zero 4 p.i.positive.ne')]
    exact hu.trans (Real.rpow_le_rpow (by linarith only [hM]) hM' (by norm_num))
  have hm' := hN p r h ht hp hd u hx hr hm hM hM' hk hd₁ hd₂ h₀ he'
  have hn := div_nonneg q.setup.bound (micro_pos h.hl h.hb p.i).le
  refine frozen_reading y (matrixCube_of_upper p.symm p.cube) rfl hn
    (m.reached_uniform W φ q p r h ht hp u.stop)
    (by rw [h₂,hg]) hs hb hb' ?_ hw hu hi hQ he ho
  rw [h₁,h₂]
  exact ⟨by rw [hs,hg]; exact hm',hv,hc⟩

end Critical.Shield.Method
