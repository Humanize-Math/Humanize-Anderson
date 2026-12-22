import PaperAlignment.EarlierTwinJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPinnedGate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Rectangular full measure on the fibers of the *raw* restriction.
An eventual assertion holds for every pair in the same fiber after removing
a single marginal null set. -/
def pin_exact (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) : Filter ((ℕ → Ω) × (ℕ → Ω)) where
  sets := {E | ∃ S : Set (ℕ → Ω), (ν₀) S = 0 ∧
    ∀ z ∉ S, ∀ z' ∉ S, rawRead W V z = rawRead W V z' → (z,z') ∈ E}
  univ_sets := ⟨∅,measure_empty,fun _ _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro E F ⟨S,hS,h⟩ hf
    exact ⟨S,hS,fun z hz z' hz' he => hf (h z hz z' hz' he)⟩
  inter_sets := by
    rintro E F ⟨S,hS,h⟩ ⟨T,hT,g⟩
    refine ⟨S ∪ T,measure_union_null hS hT,?_⟩
    intro z hz z' hz' he
    exact ⟨h z (fun a => hz (Or.inl a)) z' (fun a => hz' (Or.inl a)) he,
      g z (fun a => hz (Or.inr a)) z' (fun a => hz' (Or.inr a)) he⟩

/-- We retain the conditional pair law as well. Equality of an uncountable
family of evaluations is imposed only in the pointwise statement. -/
def pinned (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) := pin_exact W V ⊔ ae (twins W V)

theorem pin_left (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) {Q : (ℕ → Ω) → Prop} (hq : ∀ᵐ z ∂ν₀, Q z) :
    ∀ᶠ p in pinned W V, Q p.1 := by
  refine ⟨⟨_,ae_iff.mp hq,?_⟩,(Twin.first ν₀ (rawInfo W V).le).quasiMeasurePreserving.ae hq⟩
  intro z hz z' _ _
  exact not_not.mp hz

theorem pin_right (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) {Q : (ℕ → Ω) → Prop} (hq : ∀ᵐ z ∂ν₀, Q z) :
    ∀ᶠ p in pinned W V, Q p.2 := by
  refine ⟨⟨_,ae_iff.mp hq,?_⟩,(Twin.second ν₀ (rawInfo W V).le).quasiMeasurePreserving.ae hq⟩
  intro z _ z' hz _
  exact not_not.mp hz

omit [StandardBorelSpace Ω] in
theorem pin_equal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) :
    ∀ᶠ p in pin_exact W V, rawRead W V p.1 = rawRead W V p.2 :=
  ⟨∅,measure_empty,fun _ _ _ _ he => he⟩

theorem pin_all (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) {Q : ℕ → ((ℕ → Ω) × (ℕ → Ω)) → Prop}
    (hq : ∀ n : ℕ, ∀ᶠ p in pinned W V, Q n p) :
    ∀ᶠ p in pinned W V, ∀ n : ℕ, Q n p := by
  have h (n : ℕ) : ∃ S : Set (ℕ → Ω), (ν₀) S = 0 ∧
      ∀ z ∉ S, ∀ z' ∉ S, rawRead W V z = rawRead W V z' → Q n (z,z') := (hq n).filter_mono le_sup_left
  choose S hs hf using h
  refine ⟨⟨⋃ n, S n,measure_iUnion_null hs,?_⟩,ae_all_iff.mpr (fun n => (hq n).filter_mono le_sup_right)⟩
  intro z hz z' hz' he n
  exact hf n z (fun h => hz (Set.mem_iUnion.mpr ⟨n,h⟩))
    z' (fun h => hz' (Set.mem_iUnion.mpr ⟨n,h⟩)) he

theorem pin_fiber (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) {Q : ((ℕ → Ω) × (ℕ → Ω)) → Prop}
    (h : ∀ᶠ p in pinned W V, Q p) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀) S = 0 ∧
      ∀ z ∉ S, ∀ z' ∉ S, rawRead W V z = rawRead W V z' → Q (z,z') := by
  obtain ⟨T,hT,hf⟩ : ∃ T : Set (ℕ → Ω), (ν₀) T = 0 ∧
      ∀ z ∉ T, ∀ z' ∉ T, rawRead W V z = rawRead W V z' → Q (z,z') := h.filter_mono le_sup_left
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null hT
  exact ⟨S,hm,h₀,fun z hz z' hz' => hf z (fun h => hz (hs h)) z' (fun h => hz' (hs h))⟩

theorem pin_twins (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Set UnitTorus) {Q : ((ℕ → Ω) × (ℕ → Ω)) → Prop}
    (h : ∀ᶠ p in pinned W V, Q p) : ∀ᵐ p ∂twins W V, Q p :=
  h.filter_mono le_sup_right

/-- Agreement of the restrictions themselves. No extension through
a cutoff is needed, hence only one radius and the padding are charged. -/
theorem pinned_region (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ}
    (hu : r + m.padding φ h.data.i s.grid j ≤ R) :
    ∀ᶠ p in pinned W (testing R x), matchOn j (slotTape p.1) (slotTape p.2) x r := by
  refine ⟨?_,h.twin_region hj x hu⟩
  let E := testing r x
  have he : IsCompact E := Metric.isClosed_closedBall.isCompact
  letI := isCompact_iff_compactSpace.mp he
  have hh (v) (hv : v ∈ E) : Metric.closedBall v (m.padding φ h.data.i s.grid j) ⊆
      testing R x := by
    intro u hu'
    have h₁ := Metric.mem_closedBall.mp hv
    have h₂ := Metric.mem_closedBall.mp hu'
    exact Metric.mem_closedBall.mpr (by linarith only [h₁,h₂,hu,dist_triangle u v x])
  obtain ⟨p,hp,heq⟩ := raw_part W φ h.data.i m s.grid hj he hh
  let V := testing R x
  filter_upwards [(pin_left W V heq).filter_mono le_sup_left,
    (pin_right W V heq).filter_mono le_sup_left,pin_equal W V] with z ha hb hsame
  have heq' : p (rawRead W V z.1) = p (rawRead W V z.2) := congrArg p hsame
  have hv := ha.symm.trans (heq'.trans hb)
  intro k a ha'
  exact congrArg (fun f : RegionalNoiseSample E => f ⟨a,ha'⟩) (congrFun hv k)

theorem pinned_jet (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ}
    (hu : r/5 + 2*m.padding φ h.data.i s.grid j ≤ R) :
    ∀ᶠ p in pinned W (testing R x), p.1 ∈ h.safe j → p.2 ∈ h.safe j →
      Board.EarlierOn x r (h.initialJet v s.surface p.2 - h.initialJet v s.surface p.1) 0 := by
  obtain ⟨d⟩ := drive_exists hw v
  have hh : ∀ᵐ z ∂(ν₀).restrict (h.safe j), h.good 0 z :=
    (ae_restrict_mem (h.safe_meas hj.le)).mono fun _ hz =>
      ⟨(h.safe_good hz).1,fun k hk => (Nat.not_lt_zero k hk).elim⟩
  have hd := (ae_restrict_iff' (h.safe_meas hj.le)).mp
    (path_differential v hw s.surface_coupled (Nat.zero_le s.grid.k) hh _ d.tends)
  have he (n) : m.padding φ (d.along n).data.i s.grid j ≤ 2*m.padding φ h.data.i s.grid j := by
    have hs : (d.along n).data.i.ε ≤ 2*h.data.i.ε := d.size n
    unfold Method.padding
    refine max_le ?_ ?_
    · refine (mul_le_mul_of_nonneg_right hs φ.radius_nonneg).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left
        (le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)) one_le_two)
  have hb : 0 ≤ m.padding φ h.data.i s.grid j := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)

  filter_upwards [pin_left W (testing R x) hd,
    pin_right W (testing R x) hd,h.pinned_region hj x (r:=r/5) (by linarith),
    pin_all W (testing R x) (fun n => (d.along n).pinned_region hj x (r:=r/5)
      ((add_le_add le_rfl (he n)).trans hu))] with p hp hq ha hg
  intro hu' hv
  apply Board.EarlierOn.zero_of_equal
  intro f hf
  have h₁ := (ContinuousLinearMap.apply ℂ UnitTorusL2 (f:UnitTorusL2)).continuous.continuousAt.tendsto.comp
    (hp hu')
  have h₂ := (ContinuousLinearMap.apply ℂ UnitTorusL2 (f:UnitTorusL2)).continuous.continuousAt.tendsto.comp
    (hq hv)
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  have hi := h.play_initial ha hf
  have hi' := (d.along n).play_initial (hg n) hf
  rw [h.play_bottom,h.play_bottom] at hi
  rw [(d.along n).play_bottom,(d.along n).play_bottom] at hi'
  rw [hi,hi']

end Room
end Gauge
end Critical.Shield.Method.Vary

