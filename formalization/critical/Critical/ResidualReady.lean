import Critical.ResidualReplay
import Critical.ResidualActions
import Critical.ResidualFast

/-! A common localization scale for all microscopic observations
of the actual screened resolvent along the mesh. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance rsReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsReadyTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Alarm.OffBall.Collar

theorem ready_residual (hprof : m.Profiles) (L B : ℝ) :
    ∃ D A C κ : ℝ, 8 ≤ D ∧ 0 < A ∧ 0 ≤ C ∧ 0 < κ ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      (time u.s)^2/p.i.ε^4 ≤ N^(1/8:ℝ) →
      let w := Real.sqrt (time u.s)
      let y := m.tapeContact W φ q p r h ht hp hd u u.k
      SeparateTape (Seed.product P) (m.restoredTape W φ p.i r u.k) (D*w) ∧
      Frame y w (replayCost q L B*N) C κ ∧ Responsive y w A D κ := by
  obtain ⟨d,A,a,hd₀,hA,ha,h₁⟩ := local_actions hprof
  have hb : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,c,hC,hc,h₂⟩ := rapid_actual (Ω := Bool) q.setup.beta hb
  let D := max 8 (max d (m.separation φ (L+1) B))
  have hd : 8 ≤ D := le_max_left _ _
  refine ⟨D,A,C,min c a,hd,hA,hC,lt_min hc ha,?_⟩
  filter_upwards [h₁,small_sections q.setup.beta,eventually_ge_atTop (1:ℝ)] with N hN hn h₀
  intro p r h ht hp hβ u hx w y
  have hj := before_last q p r hβ u h₀ hx
  have hw : 0 < w := Real.sqrt_pos.mpr (time_pos u.s)
  have he : y.S=w^2 := (Real.sq_sqrt (time_pos u.s).le).symm
  obtain ⟨hu,hπ⟩ := hn _ u.short
  let hG := matrixCube_of_upper p.symm p.cube
  have hr : 0 ≤ replayCost q L B := abs_nonneg _
  have ht₀ : r.t u.k ≤ w^2 := u.before.trans_eq he
  refine ⟨Residual.separate φ W p.i m r hj ((m.current_padding W φ q p r h u hj).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hw.le)),
    ⟨hw,he,mul_nonneg hr (zero_le_one.trans h₀),hC,
      m.replay_bound W φ q p r h ht hp hβ u h₀ hx,?_,?_⟩,?_⟩
  · intro z x r₀ f hf
    exact Alarm.propagate p.i m r B p.c p.kinetic (Readout.reference p)
      h.good.2.1.1 u.k hw.le hj (Real.sqrt_le_sqrt u.before) z hf
  · intro z x f hf R hR
    let l := fun _ : Bool => z
    have hg : (y.duo l).G true = y.G z := ((y.duo l).inverse true).unique (y.inverse z)
    have hh := h₂ hw hu hπ hG (y.duo l) rfl he true
      (m.prepared_tape W φ q p r h ht hp hβ u u.k z) hf R
    rw [hg] at hh
    exact hh.trans (by gcongr; exact min_le_left _ _)
  · intro R hR z t x hes f hf
    have h₃ : d*w ≤ R := (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hw.le).trans hR
    have hpos := (mul_pos (zero_lt_one.trans_le hd₀) hw).trans_le h₃
    have ht₁ : w^2 ≤ 2*r.t (u.k+1) := he.symm.trans_le (u.after.trans (mul_le_mul
      (by linarith only [q.setup.small]) (r.step u.k hj).1 (r.pos _).le (by norm_num)))
    rw [he]
    refine (hN p.i r p.kinetic hG h.good.2.1.1 h.low h.hl h.hb
      (point_mass p.size.length p.mass) rfl hp u.k hj hw ht₀ ht₁ h₃ hes f hf).trans ?_
    gcongr
    exact min_le_right _ _


end Critical.Shield.Method
