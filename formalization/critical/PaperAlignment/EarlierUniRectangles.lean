import PaperAlignment.EarlierUniPinned

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectangles : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2900000
set_option Elab.async false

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

namespace Room

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar
variable [StandardBorelSpace Ω]
local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

open Alarm.OffBall


open TopologicalSpace
local notation "samples" => (SProd.sprod (ae ν₀) (ae ν₀))

omit [StandardBorelSpace Ω] in
theorem rect_restrict {S T : Set UnitTorus} {z z' : ℕ → Ω}
    (hst : S ⊆ T) (he : rawRead W T z = rawRead W T z') :
    rawRead W S z = rawRead W S z' := by
  funext i
  have hh : ∀ᵐ a ∂(volume : Measure UnitTorus), a ∉ T → i.2.val a = 0 :=
    i.2.property.mono (fun _ hx ha => hx (fun h => ha (hst h)))
  exact congrFun he (i.1,⟨i.2.val,hh⟩)

/-- One marginal null set suffices for arbitrary locations and positive
dependency radii. The factor two leaves room for a countable dense cover. -/
theorem rect_fiber (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {D : ℝ} {Q : UnitTorus → ℝ → ((ℕ → Ω) × (ℕ → Ω)) → Prop}
    (hp : ∀ x U, D ≤ U → ∀ᶠ z in pinned W (testing U x), Q x U z) :
    ∀ᶠ z in samples, ∀ (x : UnitTorus) (U : ℝ), 0 < U → D ≤ U →
      rawRead W (testing (2*U) x) z.1 = rawRead W (testing (2*U) x) z.2 →
      ∃ (x' : UnitTorus) (U' : ℝ), U + 480*dist x x' ≤ U' ∧ Q x' U' z := by
  let c := denseSeq UnitTorus
  have h (i : ℕ × ℚ) : ∃ T : Set (ℕ → Ω), (ν₀) T = 0 ∧
      ∀ a ∉ T, ∀ b ∉ T, D ≤ (i.2:ℝ) →
      rawRead W (testing i.2 (c i.1)) a = rawRead W (testing i.2 (c i.1)) b →
        Q (c i.1) i.2 (a,b) := by
    by_cases h : D ≤ (i.2:ℝ)
    · obtain ⟨S,_,hs,hh⟩ := pin_fiber W _ (hp (c i.1) (i.2:ℝ) h)
      exact ⟨S,hs,fun a ha b hb _ => hh a ha b hb⟩
    exact ⟨∅,measure_empty,fun _ _ _ _ h' => (h h').elim⟩
  choose T hT hh using h
  have hm : ∀ᵐ z ∂ν₀, ∀ i, z ∉ T i :=
    ae_all_iff.mpr (fun i => ae_iff.mpr (measure_mono_null (fun _ hx => not_not.mp hx) (hT i)))
  refine eventually_prod_iff.mpr ⟨_,hm,_,hm,?_⟩
  intro a ha b hb x U hU hD he
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq UnitTorus) x
    (U/2000) (by positivity)
  change dist x (c n) < _ at hn
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show U+480*dist x (c n) < 2*U-dist x (c n) by
    linarith only [hn,hU])
  have hd : D ≤ (r:ℝ) := by linarith only [show 0 ≤ dist x (c n) from dist_nonneg,hD,hr]
  have hs : testing (r:ℝ) (c n) ⊆ testing (2*U) x := by
    intro y hy
    change dist y (c n) ≤ _ at hy
    change dist y x ≤ _
    linarith only [hy,hr',dist_triangle_right y x (c n)]
  exact ⟨c n,r,hr.le,hh (n,r) a (ha _) b (hb _) hd (rect_restrict hs he)⟩

omit [StandardBorelSpace Ω] in
theorem rect_event {S : Set (ℕ → Ω)} {Q : ((ℕ → Ω) × (ℕ → Ω)) → Prop}
    (hS : MeasurableSet S)
    (h : ∀ᶠ z in samples, z.1 ∈ S → z.2 ∈ S → Q z) :
    ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ T ⊆ S ∧ (ν₀).real Tᶜ ≤ (ν₀).real Sᶜ ∧
      ∀ z ∈ T, ∀ z' ∈ T, Q (z,z') := by
  obtain ⟨u,hu,v,hv,hf⟩ := eventually_prod_iff.mp h
  obtain ⟨E,he,hm,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp (hu.and hv))
  refine ⟨S ∩ Eᶜ,hS.inter hm.compl,Set.inter_subset_left,?_,?_⟩
  · have hs : (S ∩ Eᶜ)ᶜ ⊆ Sᶜ ∪ E := by tauto_set
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    have hl : (ν₀).real E = 0 := by rw [Measure.real,hnull,ENNReal.toReal_zero]
    rw [hl,add_zero]
  have hg (z) (hz : z ∉ E) : u z ∧ v z := not_not.mp (fun h => hz (he h))
  intro z hz z' hz'
  exact hf (hg z hz.2).1 (hg z' hz'.2).2 hz.1 hz'.1

end Room
end Gauge
end Critical.Shield.Method.Vary
end