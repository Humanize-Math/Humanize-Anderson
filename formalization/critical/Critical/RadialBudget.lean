import Critical.RadialJump

/-! Uniform jump budget on every truncated mesh. An additional interval
of length zero is allowed at the right boundary. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialBudgetFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


theorem post_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W φ L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      |heightAt a P (j+1) X - heightAt a P j X| ≤ (N⁻¹)^3 := by
  filter_upwards [OffBall.Source.outgoing_scalar W φ m L B hm] with N hn
  intro a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  exact hn (v := b) ho ha (hp j (Nat.lt_succ_self _)).safe



theorem jump_budget (hr : AdmissibleRecord W φ q m L B J a) (hn : 1 ≤ a.i.length)
    (hk : q.setup.loss.K + 1 ≤ a.i.length) :
    ((a.r.k:ℝ)+1) * (a.i.length⁻¹)^2 ≤ 1 ∧
      (a.i.length⁻¹)^3 ≤ (a.i.length⁻¹)^2 * (coupling a.i.strength a.i.ε)^2 := by
  have hp := a.i.length_pos
  constructor
  · have hh := a.r.count.trans
      (mul_le_mul_of_nonneg_left hr.origin.start.low q.setup.loss.pos.le)
    have h₀ : (a.r.k:ℝ)+1 ≤ a.i.length^2 := by
      linarith only [hn,hh,mul_le_mul_of_nonneg_right hk hp.le]
    refine (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans_eq ?_
    rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
  · rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (inv_le_pair hr.corridor) (sq_nonneg _)

theorem coupling_small (q : Plan β) :
    ∀ᶠ N in atTop, 2*Real.pi ≤ Real.exp (β/2*N) ∧
      ∀ i, Record.Corridor N i → coupling i.strength i.ε ≤ 1 := by
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [hw.eventually (eventually_ge_atTop (2*Real.pi)),tiny_margins (2*Real.pi),
    eventually_ge_atTop (1:ℝ)] with N hπ ht hn
  refine ⟨hπ,?_⟩
  intro i hi
  refine (corridor_tiny hi).trans (le_trans ?_ (ht.trans (by norm_num)))
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (tiny_pos
    (zero_lt_one.trans_le hn)).le (tiny_small hn) (by decide)) (by positivity)

end MeanPath
end Critical.Shield.Method
