import Critical.TangentDuoCrudeSlice
import Critical.TangentDuoCrudePartition
import Critical.AnnulusFreeAtlas
import Critical.AnnulusEvenScan

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance crudePairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open Metric Channel Even
namespace Lattice
open scoped Classical
variable {n d : ℕ} {R r : ℝ} {x t : UnitTorus}

open Critical.Shield.Method.Vary.Gauge.Room
variable {K L : ℕ} {A M B g : ℝ} {m : Fin K → ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Ix" => Tag m L
local instance crudePairSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudePairBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
local instance crudePairVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option synthInstance.maxHeartbeats 120000

variable {u : Fin K} {D : GridPairs UnitTorus (Tag m L) A} {δ : ℝ}

/-- The two sites of each pair may be far apart. The displacement is the
same for every base site when the step is fixed. -/
structure CrudeLevel (D : GridPairs UnitTorus (Tag m L) A) (u : Fin K) (R δ : ℝ) : Prop where
  active : D.active.filter (fun p => p.1.1.1.val = u.val) = crudePairs u
  cost : ∀ s i, D.weight (crudePair (m:=m) u s i).1 (crudePair (m:=m) u s i).2 = mass L
  denom : ∀ (s : Step L) i, D.denom (crudePair (m:=m) u s i).1 = δ
  width : ∀ (s : Step L) i, D.radius (crudePair (m:=m) u s i).1 = R/(m u:ℝ)
  mesh : ∀ (s : Step L) i, D.cell (crudePair (m:=m) u s i).2 = (m u:ℝ)⁻¹
  test : ∀ (s : Step L) i t, D.center (crudePair (m:=m) u s i).2 t =
    t + center i + move (m u) s
  base : ∀ (s : Step L) i t, D.center (crudePair (m:=m) u s i).1 t = t + center i

theorem CrudeLevel.mem (h : CrudeLevel D u R δ) (s : Step L) (i : Site (m u)) :
    crudePair (m:=m) u s i ∈ D.active := by
  have he : crudePair (m:=m) u s i ∈ D.active.filter (fun p => p.1.1.1.val = u.val) := by
    rw [h.active]
    exact Finset.mem_image.mpr ⟨(s,i),Finset.mem_univ _,rfl⟩
  exact (Finset.mem_filter.mp he).1

theorem crude_smul_support {S : Set UnitTorus} {v : Directions n}
    (h : ∀ i, Supported (v i) S) (c : ℝ) (i : Fin n) : Supported ((c • v) i) S := by
  change Supported (c • v i) S
  filter_upwards [Lp.coeFn_smul c (v i),h i] with y hy hs hn
  rw [hy,Pi.smul_apply,hs hn,smul_zero]

theorem crude_basis (h : CrudeLevel D u R δ) (hm : 0 < (m u:ℝ)) (hR : 0 < R)
    (s : Step L) (i : Site (m u)) (t : UnitTorus) (k : Fin (n+1)) :
    Supported ((D.stencil n).h (crudePair (m:=m) u s i).2 t k)
      (ball (t+move (m u) s+center i) ((R+1)/(m u:ℝ))) := by
  change Supported (test n (D.center (crudePair (m:=m) u s i).2 t) (D.cell (crudePair (m:=m) u s i).2) k) _
  rw [h.test,h.mesh,add_right_comm t,test,oneSlot_apply]
  split
  · apply cell_support
    apply ball_subset_ball
    rw [←one_div, div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith only [hR]) hm.le
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure UnitTorus)] with y hy _
  exact hy

theorem crude_base (h : CrudeLevel D u R δ) (hm : 0 < (m u:ℝ))
    (v : Raw.Readings a UnitTorus (Tag m L) A)
    (s : Step L) (i : Site (m u)) (t : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ k, Supported ((v.motion W (D.stencil n)).primitive t (crudePair (m:=m) u s i).1 z k)
      (ball (t+center i) ((R+1)/(m u:ℝ))) := by
  let p := (crudePair (m:=m) u s i).1
  filter_upwards [v.primitive_projection W (D.stencil n) p t] with z hz
  change (v.motion W (D.stencil n)).primitive t p z ∈ Set.range ((D.stencil n).region p t) at hz
  obtain ⟨f,hf⟩ := hz
  change ∀ k, Supported ((v.motion W (D.stencil n)).primitive t p z k) _
  rw [←hf]
  intro k
  have hh := (tube n (D.level p) (D.center p t) (D.radius p)).mem.mp
    (Window.include_mem (tube_open n _ _ (D.width p)) f) k
  filter_upwards [hh] with y hy hn
  apply hy
  simp only [tube,p,h.base,h.width]
  split
  · exact fun hy => hn (ball_subset_ball
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm.le) hy)
  simp

def crudeFee (p : ℕ) (R ρ M : ℝ) :=
  (2*(2*(R+1))+1)^2 * (5*ρ)^2 * (M+M) +
  (2*(2*(R+1))+1)^2 * (5*ρ)^2 * (pairCost p * (M+M))

theorem crude_shift (h : CrudeLevel D u R δ) (hm : 0 < (m u:ℝ)) (hR : 0 < R)
    (hr : R+1 ≤ r*m u) (b : Seed.Cover r) (j : Fin b.n)
    (v : Raw.Scan Ω UnitTorus (Tag m L) A) (a : Fin (n+1) → Channel)
    {p : ℕ} (hp : p ≠ 0) (hM : 0 ≤ M) (s : Step L) (t : UnitTorus)
    (hb : ∀ i, Bound ν₀ (2*p) (v.G (crudePair (m:=m) u s i).1 t) M) :
    let V := (v.readings W a).motion W (D.stencil n)
    Bound ν₀ (2*p) (fun z => crudeCell b j (∑ i, V.term t (crudePair (m:=m) u s i) z))
      (‖-mass L / δ‖ * crudeFee p R (r*m u) M) := by
  let d := D.stencil n
  let V := (v.readings W a).motion W d
  let U (i : Site (m u)) (z : ℕ → Ω) :=
    V.localY t (crudePair (m:=m) u s i).1 z • V.h t (crudePair (m:=m) u s i).2
  let T (i : Site (m u)) (z : ℕ → Ω) :=
    V.noise t (crudePair (m:=m) u s i).2 z • V.primitive t (crudePair (m:=m) u s i).1 z
  have hp' := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  have hnn := zero_le_one.trans (pairCost_one p)
  have hy (i : Site (m u)) := v.conditional_even W a d (crudePair (m:=m) u s i).1 t hp' (hb i)
  have hu := crude_partition hp hm (le_add_of_nonneg_left hR.le) hr b j (t+move (m u) s)
    id Function.injective_id U (add_nonneg hM hM) (fun i => by
      refine (hy i).major ((hy i).measured.smul aestronglyMeasurable_const) ?_
      refine .of_forall fun z => ?_
      change ‖V.localY t (crudePair (m:=m) u s i).1 z • d.h (crudePair (m:=m) u s i).2 t‖ ≤ _
      rw [norm_smul,d.unit t _ (h.mem s i),mul_one])
    (fun i => .of_forall fun z => crude_smul_support (crude_basis h hm hR s i t)
      (V.localY t (crudePair (m:=m) u s i).1 z))
  have ht := crude_partition hp hm (le_add_of_nonneg_left hR.le) hr b j t
    id Function.injective_id T (mul_nonneg hnn (add_nonneg hM hM)) (fun i => by
      obtain ⟨e,he,hi,_⟩ := (v.readings W a).single W d t _ (h.mem s i)
      exact Even.primitive hp e he hi (hy i))
    (fun i => by
      filter_upwards [crude_base W h hm (v.readings W a) s i t] with z hz
      exact crude_smul_support hz (V.noise t (crudePair (m:=m) u s i).2 z))
  have he (z : ℕ → Ω) : crudeCell b j (∑ i, V.term t (crudePair (m:=m) u s i) z) =
      (-mass L / δ) • (crudeCell b j (∑ i, U i z) - crudeCell b j (∑ i, T i z)) := by
    have hc (i : Site (m u)) : V.term t (crudePair (m:=m) u s i) z = (-mass L / δ) • (U i z - T i z) := by
      change (-D.weight (crudePair (m:=m) u s i).1 (crudePair (m:=m) u s i).2 / D.denom (crudePair (m:=m) u s i).1) • (U i z - T i z) = _
      rw [h.cost,h.denom]
    simp_rw [hc]
    rw [←Finset.smul_sum,Finset.sum_sub_distrib,map_smul,map_sub]
  change Bound ν₀ (2*p) (fun z => crudeCell b j (∑ i, V.term t (crudePair (m:=m) u s i) z)) _
  simp_rw [he]
  exact (hu.sub ht hp').scale _


end Lattice
end Critical.Tangent.Cylindrical.Local
