import Critical.ContactBridgeCutoff
import Critical.ContactArcTape
import Critical.ContactArcSample

/-! The commutator allowance for the full past of the physical
path is valid on every later point of the current arc. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology

theorem prepared_contact (u : SectionAt r) (ω : ℕ → Ω) :
    let y := m.physicalContact W φ q p r h u ht hp hd
    Decay.Prepared (y.b.V ω) (Real.sqrt y.S) heatCost := by
  let y := m.physicalContact W φ q p r h u ht hp hd
  let d := p.kinetic
  let a := Readout.reference p
  let z := restore W ω
  let hn := h.good.2.1.1
  let k := u.k
  let v := m.data W φ p.i r k z
  have he : (m.startAt p.i r B p.c d a hn k k).V v =
      (m.live W φ p.i r B p.c d a hn k).start.V z := by
    unfold v
    generalize k = j
    cases j with
    | zero => rfl
    | succ j =>
      exact m.same_potential W φ p.i r B p.c d a hn (j+1) z j (Nat.le_succ j) (fun _ => true)
  have hc : Decay.Prepared ((m.startAt p.i r B p.c d a hn k k).V v) (Real.sqrt y.S) heatCost :=
    tape_cost_closed p.i m r B p.c d a hn k ht h.good k u.stop
      (Real.sqrt_pos.mpr y.positive) (by rw [Real.sq_sqrt y.positive.le]; exact u.before) v
  rw [he] at hc
  intro _ ψ b g h₁
  exact hc g h₁

theorem small_sections (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∀ S : ℝ, S ≤ Real.exp (-2*β*N) →
      Real.sqrt S ≤ 1 ∧ 2*Real.pi*Real.sqrt S ≤ 1 := by
  have he : Tendsto (fun N => Real.sqrt (Real.exp (-2*β*N))) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*β))).sqrt
    simpa only [Function.comp_def,id,neg_mul,Real.sqrt_zero] using hh
  have hi := he.const_mul (2*Real.pi)
  rw [mul_zero] at hi
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),
    hi.eventually (ge_mem_nhds zero_lt_one)] with N hu hp'
  intro S hs
  have hr := Real.sqrt_le_sqrt hs
  exact ⟨hr.trans hu,(mul_le_mul_of_nonneg_left hr (by positivity)).trans hp'⟩

theorem physical_cutoff (n : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ N in atTop, ∀ (p : Record.Point N L)
      (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W φ q p r h u ht hp hd
      ∀ ω a, ‖y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4) ω a‖ ≤
        U / (Real.sqrt y.S)^4 * ShortTest.ShortAt.decay (Real.sqrt y.S) 16 a.1 a.2 ^ n := by
  obtain ⟨U,hU,hc⟩ := Contact.raw_cutoff (Ω := ℕ → Ω) n q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨U,hU,?_⟩
  filter_upwards [small_sections q.setup.beta] with N hn
  intro p r h ht hp hd u y ω
  obtain ⟨hu,hπ⟩ := hn y.S u.short
  exact hc (Real.sqrt_pos.mpr y.positive) hu hπ (matrixCube_of_upper p.symm p.cube)
    y ω rfl (Real.sq_sqrt y.positive.le).symm (m.prepared_contact W φ q p r h ht hp hd u ω)

end Critical.Shield.Method
