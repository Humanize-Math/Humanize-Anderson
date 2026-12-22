import Critical.ContactQuarterTape
import Critical.LocalMaskScale
import Critical.ContactCoupling

/-! Contact observations of a prefix with no unused future noise. -/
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

open Topology RealAxis.HeatSymbol


include h in
theorem prior_index (u : SectionAt r) : u.k - 1 < r.k := by
  have ht : r.t 0 < r.t r.k := by
    rw [r.start,r.stop]
    have h₁ : 1 ≤ 8*(L+1+B+1) := by linarith only [h.hl,h.hb]
    have hn : 0 ≤ N := by linarith only [h.bottom,h₁]
    have hu := (mul_le_of_le_one_left hn q.setup.short).trans h.low
    exact (div_le_self (Real.exp_pos _).le h₁).trans_lt (Real.exp_lt_exp.mpr
      (by linarith only [hu,Nat.lt_floor_add_one p.i.length]))
  have h₀ : r.k ≠ 0 := by
    intro he
    rw [he] at ht
    exact (lt_irrefl _ ht)
  have := u.stop
  omega

include h in
theorem prior_padding (u : SectionAt r) :
    m.padding φ p.i r (u.k-1) ≤ m.separation φ (L+1) B * Real.sqrt (time u.s) := by
  have hj := prior_index W φ q p r h u
  let j := u.k-1
  have hv := m.separation_bound φ p.i r h.hl h.hb (le_refl 1) j hj
  rw [mul_one] at hv
  have he : r.t (j+1) ≤ 2^2*time u.s := by
    apply (r.drift _ hj).2.trans
    have hu : j ≤ u.k := Nat.sub_le _ _
    have hl := (r.increasing hu u.stop).trans u.before
    exact mul_le_mul (by linarith only [q.setup.small]) hl (r.pos _).le (by norm_num)
  have hh : Real.sqrt (r.t (j+1)) ≤ 2*Real.sqrt (time u.s) := by
    have h₁ := time_pos u.s
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,Real.sq_sqrt h₁.le]; exact he⟩
  have hu := hv.trans (mul_le_mul_of_nonneg_left hh (m.separation_pos φ _ _).le)
  change m.padding φ p.i r j ≤ _
  linarith only [hu,m.cellRadius_pos r zero_lt_one j]

theorem tape_equation (u : SectionAt r) (z : ℕ → Ω) :
    let j := u.k-1
    let y := m.tapeContact W φ q p r h ht hp hd u j
    let b := m.physicalContact W φ q p r h u ht hp hd
    y.b.A (m.data W φ p.i r j (restore W z)) = b.b.A z := by
  let d := p.kinetic
  let a := Readout.reference p
  let hn := h.good.2.1.1
  let v := restore W z
  change (m.startAt p.i r B p.c d a hn (u.k-1) u.k).A
    (m.data W φ p.i r (u.k-1) v) = (m.prior W r a hn (original W φ p.i B p.c d) u.k).A v
  cases u.k with
  | zero => rfl
  | succ k => exact m.same_sample W φ p.i r B p.c d a hn k v (fun _ => true)

theorem tape_reading (u : SectionAt r) (z : ℕ → Ω) (x v : UnitTorus) :
    let j := u.k-1
    let y := m.tapeContact W φ q p r h ht hp hd u j
    let b := m.physicalContact W φ q p r h u ht hp hd
    y.rawKernel (le_refl (1/4:ℝ)) (m.data W φ p.i r j (restore W z)) (x,v) =
      b.rawKernel (le_refl (1/4:ℝ)) z (x,v) := by
  intro j y b
  let t := m.data W φ p.i r j (restore W z)
  have he : y.b.A t = b.b.A z := m.tape_equation W φ q p r h ht hp hd u z
  have hh : y.G t = b.G z := by
    have hi := y.inverse t
    rw [Contact.T,he] at hi
    exact hi.unique (b.inverse z)
  rw [y.quarter_sandwich,b.quarter_sandwich,hh]
  rfl

end Critical.Shield.Method
