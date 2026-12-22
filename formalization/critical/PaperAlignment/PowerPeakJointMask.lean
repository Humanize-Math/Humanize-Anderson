import PaperAlignment.PowerPeakSchedule

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

variable {Y F : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)} {J : ℕ} {K C : ℝ} 

theorem Tally.at_sample {Z : Type} {L : ∀ j, Fin (r.tiles j).n → Set Z} {u : Z} {z : ℕ → Ω}
    (h : PointCount r L (A^(2*⌈d⌉₊+2)-2) J u ∧ PolynomialCount r L d K u ∧ AllRadii r L C c u)
    (hy : ∀ j < r.k, ∀ i, z ∈ F j i → u ∈ L j i) :
    Tally r F J d K C c z := by
  have hh (j) (hj : j < r.k) (x : UnitTorus) (b : ℝ) :
      (((r.tiles j).litNear (fun i => z ∈ F j i) x b).card:ℝ) ≤
        (((r.tiles j).litNear (fun i => u ∈ L j i) x b).card:ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hl,hm⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hi
    exact ((r.tiles j).litNear_iff _ _ _ _).mpr ⟨hl,hy _ hj _ hm⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨t,ht,ht'⟩ := h.1 x
    exact ⟨t,ht,fun j hj u hx hf => ht' j hj u hx (hy j hj u hf)⟩
  · intro x b hb
    exact (Finset.sum_le_sum (fun j hj => hh j
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) x (4*A^d*b))).trans (h.2.1 x b hb)
  intro j hj x b hb
  exact (hh _ hj _ _).trans (h.2.2 _ hj x b hb)


theorem Tally.measurable (hy : ∀ j < r.k, ∀ i, MeasurableSet (Y j i)) :
    MeasurableSet {z | ¬ Tally r Y J d K C c z} := by
  let L := (j : Fin r.k) → Fin (r.tiles j.val).n → Bool
  let v (z : ℕ → Ω) : L := fun j i => if z ∈ Y j.val i then true else false
  have hv : Measurable v := measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun i =>
      measurable_const.ite (hy j.val j.isLt i) measurable_const
  let E := {w : L | ∃ z, v z = w ∧ ¬ Tally r Y J d K C c z}
  have he : {z | ¬ Tally r Y J d K C c z} = v ⁻¹' E := by
    ext z
    constructor
    · exact fun hz => ⟨z,rfl,hz⟩
    rintro ⟨u,he,hu⟩ hz
    refine hu (Tally.at_sample (z:=u) (u:=z) (L:=Y) hz ?_)
    intro j hj i hi
    have hh := congrFun (congrFun he ⟨j,hj⟩) i
    simpa [v,hi] using hh.symm
  rw [he]
  exact hv (Set.toFinite E).measurableSet
end Critical.Shield.Spatial.PulsePeak
end


noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

variable {Y F : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)} {J : ℕ} {K C : ℝ} 


theorem Tally.union {z : ℕ → Ω} {J' : ℕ} {K' C' c' : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hC' : 0 ≤ C') (hY : Tally r Y J d K C c z) (hF : Tally r F J' d K' C' c' z) :
    Tally r (fun j i => Y j i ∪ F j i) (J+J') d (K+K') (C+C') (min c c') z := by
  have hh (j) (x : UnitTorus) (b : ℝ) :
      (((r.tiles j).litNear (fun i => z ∈ Y j i ∪ F j i) x b).card:ℝ) ≤
        (((r.tiles j).litNear (fun i => z ∈ Y j i) x b).card:ℝ) +
          (((r.tiles j).litNear (fun i => z ∈ F j i) x b).card:ℝ) := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
    intro i hi
    obtain ⟨hl,hm⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hi
    exact Finset.mem_union.mpr (Or.imp
      (fun h => ((r.tiles j).litNear_iff _ _ _ _).mpr ⟨hl,h⟩)
      (fun h => ((r.tiles j).litNear_iff _ _ _ _).mpr ⟨hl,h⟩) hm)
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨t,ht,ht'⟩ := hY.1 x
    obtain ⟨u,hu,hu'⟩ := hF.1 x
    refine ⟨t ∪ u,(Finset.card_union_le _ _).trans (Nat.add_le_add ht hu),?_⟩
    intro j hj i hx hz
    exact Finset.mem_union.mpr (Or.imp (ht' _ hj _ hx) (hu' _ hj _ hx) hz)
  · intro x b hb
    refine (Finset.sum_le_sum (fun j _ => hh j x (4*A^d*b))).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hY.2.1 x b hb) (hF.2.1 x b hb)
  intro j hj x b hb
  refine (hh j x (4*b)).trans ((add_le_add (hY.2.2 _ hj x b hb) (hF.2.2 _ hj x b hb)).trans ?_)
  rw [add_mul]
  have hc : ∀ a : ℝ, min c c' ≤ a → Real.exp (-a*A) ≤ Real.exp (-(min c c')*A) :=
    fun a ha => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hA)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hc _ (min_le_left _ _)) (by positivity))) hC)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hc _ (min_le_right _ _)) (by positivity))) hC')
end Critical.Shield.Spatial.PulsePeak
end


noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

variable {Y F : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)} {J : ℕ} {K C : ℝ} 


open Alarm.Mass Outer
variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem mask_transfer (m : Method s) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff) (r : Mesh s A τ)
    (B b : ℝ) (δ : Kinetic) (a : RealAxis.HeatSymbol) {n : ℝ} (hn : 0 < n)
    (hh : let L := m.active W φ i r B b δ a hn
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ H ∧ ∀ z ∉ E,
      PointCount r L (A^(2*⌈d⌉₊+2)-2) J z ∧ PolynomialCount r L d K z ∧ AllRadii r L C c z) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ H ∧
      ∀ z ∉ E, Tally r (m.readMask W φ i r B b δ a hn) J d K C c z := by
  let L := m.active W φ i r B b δ a hn
  let Y := m.readMask W φ i r B b δ a hn
  let U := {z | ¬ Tally r Y J d K C c z}
  obtain ⟨E,hE,hp,he⟩ := hh
  have hm : MeasurableSet U := Tally.measurable (fun j _ => m.readMask_meas W φ i r B b δ a hn j)
  refine ⟨U,hm,?_,fun _ hz => not_not.mp hz⟩
  obtain ⟨F,hF,hg⟩ := m.source_rebuild W φ i r r.k
  rw [← hF.measureReal_preimage hm.nullMeasurableSet]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hp
  filter_upwards [hg] with u hu
  intro hf
  by_contra hv
  refine hf (Tally.at_sample (z:=F u) (u:=u) (L:=L) (he u hv) ?_)
  intro j hj l hl
  change m.data W φ i r j (restore W (F u)) ∈ m.event i r B b δ a hn j l at hl
  rw [hu j hj.le] at hl
  unfold L
  rw [m.active_eq]
  exact hl
end Critical.Shield.Spatial.PulsePeak
end
