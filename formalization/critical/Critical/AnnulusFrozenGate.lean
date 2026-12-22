import Critical.AnnulusFrozenHeights
import Critical.RollingGate

/-! Compact tests for continuation at a moving physical parameter.
Each closed mesh arc contributes separately, so a jump is tested on
both sides. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenGateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

private theorem frozen_sigma_joint {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (F : ℝ × (Σ i, X i) → ℝ)
    (h : ∀ i, ContinuousOn (fun p : ℝ × X i => F (p.1,⟨i,p.2⟩)) (D ×ˢ univ)) :
    ContinuousOn F (D ×ˢ univ) := by
  let g : (Σ i, (X i × D)) → ℝ := fun z => F (z.2.2,⟨z.1,z.2.1⟩)
  have hg : Continuous g := by
    apply continuous_sigma
    intro i
    exact (h i).comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
      (fun p => ⟨p.2.property,mem_univ _⟩)
  rw [continuousOn_iff_continuous_restrict]
  let k : (D ×ˢ (univ : Set (Σ i, X i))) → (Σ i, X i) × D :=
    fun p => (p.val.2,⟨p.val.1,p.property.1⟩)
  have hk : Continuous k :=
    continuous_subtype_val.snd.prodMk (continuous_subtype_val.fst.subtype_mk _)
  exact hg.comp (Homeomorph.sigmaProdDistrib.continuous.comp hk)

variable {M : ℝ → ℝ} {f : ℝ → State} {y R : ℝ}
  (hM : ContinuousOn M D) (hf : ContinuousOn f D)
  (hl : ∀ t ∈ D, N ≤ M t) (hu : ∀ t ∈ D, M t ≤ (⌊N⌋₊:ℝ)+1)
  (hs : ∀ t ∈ D, Trajectory.Body.Safe β J (M t) (f t))

private theorem frozen_prices_core (k : ℕ) (I : ℕ → Set ℝ)
    (hi : ∀ i, IsCompact (I i)) (H : ℝ → ℕ → ℝ → ℝ) (v : ℝ → ℝ)
    (hv : ContinuousOn v D) (hp : ∀ t, 0 < v t)
    (hh : ∀ i ≤ k, ContinuousOn (fun p : ℝ × ℝ => H p.1 i p.2) (D ×ˢ I i))
    (hr : 0 < R) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (F : ℝ × Y → ℝ),
      ContinuousOn F (D ×ˢ univ) ∧ ∀ t ∈ D,
        ((∀ i ≤ k, ∀ u ∈ I i, u ≤ y → |H t i u| ≤ 5*R*v t) ↔ ∀ z, F (t,z) ≤ 0) ∧
        ((∀ i ≤ k, ∀ u ∈ I i, u ≤ y → |H t i u| ≤ 5*(19/20*R)*v t) → ∀ z, F (t,z) < 0) := by
  let X (i : Fin (k+1)) := I i ∩ Iic y
  letI (i : Fin (k+1)) : CompactSpace (X i) :=
    isCompact_iff_compactSpace.mp ((hi i).inter_right isClosed_Iic)
  let Y := Σ i : Fin (k+1), ↥(X i)
  let F (z : ℝ × Y) :=
    |H z.1 z.2.1 z.2.2| - 5*R*v z.1
  refine ⟨Y,inferInstance,inferInstance,F,?_,?_⟩
  · apply frozen_sigma_joint F
    intro i
    have he : Continuous (fun p : ℝ × (X i) => (p.1,(p.2:ℝ))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hc : ContinuousOn (fun p : ℝ × (X i) => H p.1 i p.2)
        (D ×ˢ univ) :=
      (hh i (Nat.le_of_lt_succ i.isLt)).comp
        he.continuousOn
        (fun p hp => ⟨hp.1,p.2.property.1⟩)
    exact hc.abs.sub (continuousOn_const.mul
      (hv.comp continuous_fst.continuousOn (fun _ hp => hp.1)))
  intro t _
  constructor
  · constructor
    · rintro h ⟨i,v⟩
      exact sub_nonpos.mpr (h i (Nat.le_of_lt_succ i.isLt) v v.property.1 v.property.2)
    intro h i hi v hv hle
    exact sub_nonpos.mp (h ⟨⟨i,Nat.lt_succ_of_le hi⟩,⟨v,hv,hle⟩⟩)
  rintro h ⟨i,v⟩
  apply sub_neg.mpr
  exact (h i (Nat.le_of_lt_succ i.isLt) v v.property.1 v.property.2).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hr]) (hp t))

include hM hf hl hu hs in
theorem locked_cover (hr : 0 < R) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (F : ℝ × Y → ℝ),
      ContinuousOn F (D ×ˢ univ) ∧ ∀ t ∈ D,
        (Through (s.lockedRolling (M t) (f t)) P y R ↔ ∀ z, F (t,z) ≤ 0) ∧
        (Through (s.lockedRolling (M t) (f t)) P y (19/20*R) → ∀ z, F (t,z) < 0) := by
  let a t := s.lockedRolling (M t) (f t)
  have hv : ContinuousOn (fun t => (a t).i.variance) D := by
    exact (hf.snd.fst.pow 2).congr (fun t ht =>
      congrArg (fun w : ℝ => w^2) (s.moving_values M f t (hs t ht).toInside (hl t ht)).2.1)
  exact frozen_prices_core (y := y) s.grid.k s.grid.arc (fun _ => isCompact_Icc)
    (fun t => heightAt (a t) P) (fun t => (a t).i.variance) hv
    (fun t => (a t).i.variance_pos) (fun _ => s.locked_joint M f hM hf hl hu hs) hr

include hM hf hl hu hs in
theorem locked_margin (hr : 0 < R) {t : ℝ} (ht : t ∈ D)
    (he : Through (s.lockedRolling (M t) (f t)) P y (19/20*R)) :
    ∀ᶠ u in 𝓝[D] t, Through (s.lockedRolling (M u) (f u)) P y R := by
  obtain ⟨Y,_,_,F,hF,h⟩ := s.locked_cover (y := y) hM hf hl hu hs hr
  let G (p : D × Y) := F (p.1,p.2)
  have hc : Continuous G :=
    hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  let t₀ : D := ⟨t,ht⟩
  have hh : ∀ᶠ u in 𝓝 t₀, ∀ z, G (u,z) < 0 :=
    (Trajectory.open_tests G hc).mem_nhds ((h t ht).2 he)
  change ∀ᶠ u in 𝓝[D] (t₀:ℝ), _
  rw [← map_nhds_subtype_val]
  exact (eventually_map.mpr (hh.mono fun u h' =>
    (h _ u.property).1.mpr (fun z => (h' z).le)))

end Gauge
end Critical.Shield.Method.Vary
