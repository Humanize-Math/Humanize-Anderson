import Critical.AnnulusEvenNormalize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenHighFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



def Higher (d : Board s w N θ M) (X : TangentV) (p : ℕ) (H c : ℝ) : Prop :=
  ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H ∧
  (∀ l ≤ s.grid.k, Even.Capped ν₀ p (fun z => d.room.self_of_nhds.tangentJet l z
      (forward (r₀) w.2.1.2.1 X)) (Real.exp (c*A)*H)) ∧
  ∀ {k} (hk : k ≤ endIndex) (l : ℕ), l ≤ s.grid.k →
    Even.Capped ν₀ p (d.U hk X l) (Real.exp (c*A)*H)

theorem high_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles)
    {p : ℕ} (hn : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {Y : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Y →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*Y →
        d.Higher X (2*p) Y c := by
  obtain ⟨c,hc,he⟩ := jet_high (Nat.mul_pos (by decide : 0 < 2) hn) W φ m B hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and
    ((annularGain_large p).and (Room.coord_small (W:=W) (B:=B) φ m))
  let v := c+historyExponent m+52
  have hc' := historyExponent_nonneg m
  refine ⟨v,by unfold v;linarith only [hc,hc'],?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hl hw X Y hf hs
  obtain ⟨hjet,hgain,hcoord⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*Y ≤ Real.exp (v*A)*Y :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) hy
  refine ⟨hf.trans (hm (by unfold v;linarith only [hc,hc'])),?_,?_⟩
  · intro l hℓ
    refine (hjet d hl hw X l hℓ).mono ((mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans ?_)
    rw [←mul_assoc,←Real.exp_add,show c*A+13*A=(c+13)*A by ring]
    exact hm (by unfold v;linarith only [hc'])
  · intro k hk l hℓ
    refine (d.response_ceiling hn.ne' hk X (hcoord _ heps _) hgain l hℓ).mono
      ((mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_)
    rw [←mul_assoc,←Real.exp_add,show (historyExponent m+39)*A + 13*A =
        (historyExponent m+52)*A by ring]
    exact hm (by unfold v;linarith only [hc])

theorem trial_high (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
        ∀ (x : TangentV) {j : ℕ}, j ≤ Tangent.Radii.count N A θ →
          let z := h.geometry d.fit hg hq
          let p := z.budget h.ready
          let X := Tangent.Match.trial a b p.g x
          let H := d.request p z.size x X j
          d.Higher X 256 (max 1 H) c ∧ (X.1 = 1 → d.Higher X 256 H c) := by
  obtain ⟨c,hc,he⟩ := high_moments W φ m B hp (by decide : 0 < 128)
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with N hf
  intro A θ M C s w d hl h hg hq a b ha hb x j hj z p X H
  have hw : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (matched_bounds h hg hq ha hb d.fit.low).2.2
  have hi := d.trial_request h hg hq ha hb x hj
  have hu := hi.trans (mul_le_mul_of_nonneg_left (le_max_right 1 H) (Real.exp_pos _).le)
  refine ⟨hf d hl hw X hu ?_,fun hx => hf d hl hw X hi ((actual_price s.pos.le hx).trans hi)⟩
  have h₀' := s.pos
  by_cases hn : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · rw [scaling,Shot.factor,if_pos hn]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp_iff.mpr (by positivity)) (le_max_left _ _)
  exact (balancing_norm h₀'.le hn).trans hu

end Board
end Gauge
end Critical.Shield.Method.Vary

