import Critical.ResidualReady
import Critical.ResidualBorn
import Critical.ResidualActual
import Critical.ResidualGrowth
import Critical.ResidualClose

/-! The centered quadratic error at the first contact. The two
terms use the same local sample and the same separation margin. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance rsPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsPhysicalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Outer.Residual RealAxis.HeatSymbol


open Charge
open Trajectory (probeValue centeredRead)

theorem physical_square (hprof : m.Profiles) (B L J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) {x M δ : ℝ},
      |x| ≤ 2*β/1000 → (∀ j < u.k, m.prefixAlarm W φ q p r x h.good.2.1.1 j) →
      |p.c-1| ≤ J*p.g^2/p.i.ε^2 → 1 ≤ M → M ≤ N → 0 < δ → δ ≤ 1/100 →
      let y := m.physicalContact W φ q p r h u ht hp hd
      p.i.ε^2 ≤ y.S → y.S^2/p.i.ε^4 ≤ N^(1/8:ℝ) →
      let F := probeValue (remainder φ (Seed.copy W 0) p.i y p.g p.c)
      (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂π₀) <
        p.g^2*(p.g^2*M^(-δ)/16384)^2 := by
  obtain ⟨D,A,C,κ,hD,hA,hC,hκ,h₁⟩ := m.ready_residual W φ q hprof L B
  obtain ⟨U,ρ,hU,hρ,h₂⟩ := rapid_free (Ω := ℕ → Ω) (δ := β)
  have hd₀ : 0 < D := by linarith only [hD]
  have hv : 0 ≤ rawScale φ := by unfold rawScale; positivity
  have hc := charge_nn hv J
  let G := 2560*U*Residual.charge (rawScale φ) J
  let B₀ := replayCost q L B
  have hg : 0 ≤ G := by unfold G;positivity
  have hb : 0 ≤ B₀ := abs_nonneg _
  have hh := Residual.centered_window (φ := φ) (W := Seed.copy W 0) hd₀ (lt_min hκ hρ)
    (Residual.fullPrice A B₀ C β+G) 3 hv hj q.setup.beta
  filter_upwards [h₁,small_sections q.setup.beta,m.physical_controlled W φ q B L J hj,hh]
    with N hn hn' ht₀ hN
  intro p r h ht hp hd u x M δ hx hr hm hM hM' hd₁ hd₂ y hu hx' F
  let w := Real.sqrt (time u.s)
  have hw : 0 < w := Real.sqrt_pos.mpr (time_pos u.s)
  have he : y.S=w^2 := (Real.sq_sqrt (time_pos u.s).le).symm
  obtain ⟨hw',hπ⟩ := hn' _ u.short
  obtain ⟨hs,hf,ha⟩ := hn p r h ht hp hd u hx'
  have ht' := ht₀ p r h ht hp hd u hx hr hm hu hx'
  have hT := m.restoredTape_meas W φ p.i r u.k
  have h₃ := hf.localized (P := Seed.product P) hA.le hD hκ.le ha hT
    (m.current_exact W φ q p r h ht hp hd u)
  have hK : Residual.Rapid (y.a.shortGreen y.s) w U ρ :=
    h₂ hw hw' hπ (matrixCube_of_upper p.symm p.cube) y rfl he
  have h₄ := ht'.born_local hw he hU hK hT (restore_field W φ p.i)
  have h₅ := hM.trans hM'
  have hE := Residual.full_nn hA.le (mul_nonneg hb (zero_le_one.trans h₅)) hC q.setup.beta
  have h₆ := Residual.Local.diff
    (h₃.weaken hw hd₀ hE le_rfl (min_le_left κ ρ))
    (h₄.weaken hw (by norm_num) hg (by linarith only [hD] : 4 ≤ D) (min_le_right κ ρ))
    (Residual.split φ (Seed.copy W 0) p.i y p.g p.c)
  exact hN (point_rates p).1 (sq_pos_of_pos p.g_positive) (point_rates p).2
    (point_scale p hu hj hm).1 hx' hM hM' hd₁ hd₂ hw hw' he (add_nonneg hE hg)
    (total_growth hA.le hb hC q.setup.beta hg h₅) ht' hs h₆


end Critical.Shield.Method
