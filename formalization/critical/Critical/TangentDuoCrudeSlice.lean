import Critical.AnnulusFrozenIntegrable
import Critical.AnnulusPattern
import Critical.AnnulusGrid
import Critical.AnnulusAtlasProjection
import Critical.AnnulusPrepared

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance crudeSliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open Metric Channel Even
namespace Lattice
open scoped Classical
variable {n d : ℕ} {R r : ℝ} {x t : UnitTorus}

variable {K L : ℕ} {A M B g : ℝ} {m : Fin K → ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Ix" => Tag m L
local instance crudeSliceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeSliceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
local instance crudeSliceVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option synthInstance.maxHeartbeats 120000

/-- The submotion carried by one lattice level, after translation averaging. -/
def crudeSlice (V : Motion (ℕ → Ω) UnitTorus (Ix) (Directions n))
    (j : ℕ) (z : ℕ → Ω) :=
  ∫ t, ∑ p ∈ (V.active t).filter (fun p => p.1.1.1.val = j), V.term t p z

theorem crude_disassemble (v : Raw.Readings a UnitTorus (Ix) A)
    (d : GridPairs UnitTorus (Ix) A) {i : ℕ}
    (hi : ∀ p ∈ d.active, p.1.1.1.val < i) :
    let V := v.motion W (d.stencil n)
    ∀ᵐ z ∂ν₀, V.average volume z = ∑ j ∈ Finset.range i, crudeSlice V j z := by
  let V := v.motion W (d.stencil n)
  have he (p : (Ix) × (Ix)) (hp : p ∈ d.active) :
      ∀ᵐ z ∂ν₀, Integrable (fun t => V.term t p z) volume :=
    ((Pieces.term_lp W v (d.stencil n) (ν:=volume) p hp 1).integrable
      (by norm_num)).prod_right_ae
  filter_upwards [(ae_ball_iff d.active.countable_toSet).mpr he] with z hz
  let S (j : ℕ) := d.active.filter fun p => p.1.1.1.val = j
  have hj (j : ℕ) (_ : j ∈ Finset.range i) :
      Integrable (fun t => ∑ p ∈ S j, V.term t p z) volume :=
    integrable_finset_sum _ (fun p hp => hz p (Finset.mem_filter.mp hp).1)
  change (∫ t, ∑ p ∈ d.active, V.term t p z) =
    ∑ j ∈ Finset.range i, ∫ t, ∑ p ∈ S j, V.term t p z
  rw [←integral_finset_sum _ hj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  exact (Finset.sum_fiberwise_of_maps_to (g:=fun p : (Ix) × (Ix) => p.1.1.1.val)
    (s:=d.active) (t:=Finset.range i) (fun p hp => Finset.mem_range.mpr (hi p hp))
    (fun p => V.term t p z)).symm

def crudePair (u : Fin K) (s : Step L) (i : Site (m u)) : (Ix) × (Ix) :=
  ((⟨u,i,s⟩,false),(⟨u,i,s⟩,true))

def crudePairs (u : Fin K) : Finset ((Ix) × (Ix)) :=
  Finset.univ.image (fun p : Step L × Site (m u) => crudePair u p.1 p.2)

theorem crude_filtered (u : Fin K) :
    (edges m L).filter (fun p => p.1.1.1.val = u.val) = crudePairs (m:=m) (L:=L) u := by
  ext p
  constructor
  · intro hp
    obtain ⟨he,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨w,i,s⟩,_,rfl⟩ := Finset.mem_image.mp he
    have hw : w = u := Fin.ext hp
    subst w
    exact Finset.mem_image.mpr ⟨(s,i),Finset.mem_univ _,rfl⟩
  intro hp
  obtain ⟨⟨s,i⟩,_,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨u,i,s⟩,Finset.mem_univ _,rfl⟩,rfl⟩

theorem crude_filtered_before (u : Fin K) {i : ℕ} (hi : u.val < i) :
    ((edges m L).filter (fun p => p.1.1.1.val < i)).filter
      (fun p => p.1.1.1.val = u.val) = crudePairs (m:=m) (L:=L) u := by
  rw [←crude_filtered, Finset.filter_filter]
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun hp => ⟨hp.1, hp.2.2⟩,
    fun hp => ⟨hp.1, hp.2.trans_lt hi, hp.2⟩⟩

theorem crudePairs_sum {H : Type*} [AddCommMonoid H] (u : Fin K)
    (f : (Ix) × (Ix) → H) :
    ∑ p ∈ crudePairs u, f p = ∑ s : Step L, ∑ i : Site (m u), f (crudePair u s i) := by
  have hi : Function.Injective (fun p : Step L × Site (m u) => crudePair u p.1 p.2) := by
    rintro ⟨s,i⟩ ⟨s',i'⟩ h
    simpa [crudePair,and_comm] using h
  rw [crudePairs,Finset.sum_image hi.injOn,Fintype.sum_prod_type]


end Lattice
end Critical.Tangent.Cylindrical.Local
