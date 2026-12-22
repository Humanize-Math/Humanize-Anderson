import Critical.AnnulusFreeSharp
import Critical.AnnulusFreeTorus

/-! Scale-independent 128th moment bounds on translated four-dimensional
meshes. An interaction range of b cells costs O(b²) for one average
and O(b⁴) for an array of separated pairs. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

abbrev Cell (n : ℕ) := Fin 4 → Fin n

def tile {n : ℕ} (x : UnitTorus) (i : Cell n) := x + unitScreeningGridCentre n i

def colours (b : ℕ) : ℝ := ((2:ℝ)*b+1)^2

theorem colours_eq (b : ℕ) :
    Real.sqrt (Fintype.card (Fin ((2*b+1)^4)):ℝ) = colours b := by
  rw [Fintype.card_fin]
  unfold colours
  push_cast
  rw [show (4:ℕ) = 2*2 by norm_num, pow_mul]
  exact Real.sqrt_sq (sq_nonneg _)

def tileCost := (2:ℝ)^(7^4+7^4:ℕ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (r : Regions UnitTorus μ) {n b : ℕ}
  {F G : Cell n → Ω → ℝ} {w B C D : ℝ}

theorem Regions.mesh_sum (hn : 0 < n) (hb : 2*w ≤ (b:ℝ)/n)
    (hf : Centered μ F B) (hB : 0 ≤ B) (hd : 0 ≤ D)
    (a : Cell n → ℝ) (x : UnitTorus) (ha : (∑ i, a i^2) ≤ D^2)
    (hF : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (F i)) :
    eLpNorm (linear Finset.univ a F) 128 μ ≤ ENNReal.ofReal (colours b*(16*B*D)) := by
  obtain ⟨c,hc⟩ := translated (b:=b) hn
  rw [← colours_eq]
  refine linear_sharp hf hB hd a c ha ?_
  intro e
  refine r.independent (U:=fun i => closedBall (tile x i.1) w) ?_ (fun _ => hF _)
  intro i j hij
  have he := ((Finset.mem_filter.mp i.property).2).trans
    ((Finset.mem_filter.mp j.property).2).symm
  exact ball_sep (hb.trans_lt (hc x _ _ (fun h => hij (Subtype.ext h)) he))

theorem Regions.mesh_pairs (hn : 0 < n) (hw : 0 < w) (hu : w ≤ 1) (hb : 2*w ≤ (b:ℝ)/n)
    (hf : Centered μ F B) (hg : Centered μ G C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ D)
    (a : Cell n → Cell n → ℝ) (x : UnitTorus)
    (hF : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (F i))
    (hG : ∀ j, Measurable[r.info (closedBall (tile x j) w)] (G j))
    (ha : (∑ i, ∑ j, a i j ^ 2) ≤ D ^ 2)
    (he : ∀ i j, a i j ≠ 0 → 6*w ≤ dist (tile x i) (tile x j)) :
    eLpNorm (array Finset.univ Finset.univ a F G) 128 μ ≤ ENNReal.ofReal
      (colours b*((colours b*(254*B*C*tileCost))*D)) := by
  obtain ⟨p⟩ := Seed.cover hw
  obtain ⟨c,hc⟩ := translated (b:=b) hn
  let u := fun i : Cell n => tags p.center w (tile x i)
  have ht (i : Cell n) (_ : i ∈ Finset.univ) : (u i).card ≤ 7^4 :=
    overlap p hw hu _
  rw [← colours_eq]
  refine array_sharp hf hg hB hC hd a c c ht ht ha
    (fun i _ j _ h => tags_far p.center (he i j h)) ?_
  intro e f s hs t hT h
  have aux {a : Fin ((2*b+1)^4)} {l : Finset (Cell n)}
      (hl : l ⊆ {i ∈ (Finset.univ : Finset (Cell n)) | c i = a}) :
      ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
        Disjoint (closedBall (tile x i) w) (closedBall (tile x j) w) := by
    intro i hi j hj hij
    have hh := ((Finset.mem_filter.mp (hl hi)).2).trans
      ((Finset.mem_filter.mp (hl hj)).2).symm
    exact ball_sep (hb.trans_lt (hc x _ _ hij hh))
  exact r.sides hF hG (aux hs) (aux hT) fun i hi j hj =>
    tags_overlap (fun z => ⟨p.label z,p.near z⟩) hw (h i hi j hj)

end Critical.Tangent.FreeSum
