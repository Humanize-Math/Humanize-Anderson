import Critical.LocalMaskRegional
import Critical.LocalMaskSimulation

/-! Local factorization of the activation event. A separating Borel set
in the finite product of regional sample spaces avoids making any
measurable choice of an extension to the whole torus. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

private theorem factor_set {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {S : Set X} (hs : MeasurableSet S)
    (hu : ∀ x y, f x = f y → x ∈ S → y ∈ S) :
    ∃ T : Set Y, MeasurableSet T ∧ S = f ⁻¹' T := by
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (hu x y he.symm hx)
  obtain ⟨T,ht,hc,hm⟩ :=
    (hs.analyticSet_image hf).measurablySeparable (hs.compl.analyticSet_image hf) hd
  refine ⟨T,hm,Set.Subset.antisymm (fun x hx => ht (Set.mem_image_of_mem _ hx)) ?_⟩
  exact fun x hx => by
    by_contra hn
    exact Set.disjoint_left.mp hc (Set.mem_image_of_mem f (Set.mem_compl hn)) hx

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

variable (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {x : UnitTorus} {R : ℝ} {u v : Tape j}

private theorem agree_base (h : ∀ k, ∀ z ∈ testing R x, (u k z).re = (v k z).re) :
    AgreeOn ((base i B c d j).A u) ((base i B c d j).A v) x R := by
  intro f hf
  let V (t : Tape j) := clampedPotential B i.strength i.ε (t 0) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
  have he : torusMultiplication (V u) (f:UnitTorusL2) =
      torusMultiplication (V v) (f:UnitTorusL2) := by
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe (V u) (f:UnitTorusL2),
      torusMultiplication_coe (V v) (f:UnitTorusL2)] with z hz hu hv
    rw [hu,hv]
    by_cases h₀ : z ∈ testing R x
    · simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,h 0 z h₀]
    · rw [hz h₀,mul_zero,mul_zero]
  change (⟪d.D f + -torusMultiplication (V u) f,(f:UnitTorusL2)⟫_ℂ).re =
    (⟪d.D f + -torusMultiplication (V v) f,(f:UnitTorusL2)⟫_ℂ).re
  rw [he]

private theorem local_paint (hn' : 1 ≤ n) (k : ℕ)
    (h : AgreeOn ((m.startAt i r B c d a hn j k).A u) ((m.startAt i r B c d a hn j k).A v)
      x (R + m.reach n (Real.sqrt (r.t (k+1)))))
    {z : UnitTorus} (hz : z ∈ testing (R + Real.sqrt (r.t (k+1))) x)
    (hu : ∀ l, (u l z).re = (v l z).re) :
    let p := (m.replay r a j n).paint r hn (base i B c d j)
    p.m k u z = p.m k v z := by
  intro p
  unfold p
  rw [Rule.equation]
  apply Choice.mask_local (m.test r a n k (m.startAt i r B c d a hn j k)) m.d _
    (jitter r j n k)
  · simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hu]
  · intro y hy
    change dist z x ≤ R + Real.sqrt (r.t (k+1)) at hz
    exact m.choice_local r a hn' k _ h y
      (by linarith only [dist_triangle y z x,hz,hy,dist_comm y z])

private theorem local_start (hn' : 1 ≤ n) (k : ℕ)
    (h : ∀ l, ∀ z ∈ testing (R + m.cost r n k) x, (u l z).re = (v l z).re) :
    AgreeOn ((m.startAt i r B c d a hn j k).A u) ((m.startAt i r B c d a hn j k).A v) x R := by
  induction k generalizing R with
  | zero =>
    rw [cost,Finset.range_zero,Finset.sum_empty,add_zero] at h
    exact agree_base i B c d j h
  | succ k ih =>
    let w := Real.sqrt (r.t (k+1))
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have hr : R + m.cost r n (k+1) = R + m.reach n w + m.cost r n k := by
      rw [m.cost_step]; unfold w; ring
    rw [hr] at h
    have hh := ih h
    apply (m.replay r a j n).update_local r hn (base i B c d j) k
      (hh.mono (le_add_of_nonneg_right (hw.le.trans (m.reach_large hn' hw))))
    intro z hz
    apply m.local_paint i r B c d a hn j hn' k hh hz
    intro l
    have hc : 0 ≤ m.cost r n k := Finset.sum_nonneg fun i _ =>
      (Real.sqrt_nonneg _).trans (m.reach_large hn' (Real.sqrt_pos.mpr (r.pos (i+1))))
    exact h l z (Metric.closedBall_subset_closedBall
      ((add_le_add_left (m.reach_large hn' hw) R).trans (le_add_of_nonneg_right hc)) hz)

def cellRadius (n : ℝ) (j : ℕ) := (m.dependency*n + 1) * Real.sqrt (r.t (j+1))

theorem cellRadius_pos (hn : 0 < n) (j : ℕ) : 0 < m.cellRadius r n j :=
  mul_pos (add_pos (mul_pos m.dependency_pos hn) zero_lt_one) (Real.sqrt_pos.mpr (r.pos _))

theorem event_local (hn' : 1 ≤ n) (hj : j < r.k) (t : Fin (r.tiles j).n)
    (he : parts (testing (m.cellRadius r n j) ((r.tiles j).center t)) u =
      parts (testing (m.cellRadius r n j) ((r.tiles j).center t)) v)
    (hu : u ∈ m.event i r B c d a hn j t) : v ∈ m.event i r B c d a hn j t := by
  let w := Real.sqrt (r.t (j+1))
  let y := (r.tiles j).center t
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hm (l) (z) (hz : z ∈ testing (m.cellRadius r n j) y) : (u l z).re = (v l z).re :=
    congrArg (fun f : RegionalNoiseSample (testing (m.cellRadius r n j) y) => f (⟨z,hz⟩ : testing (m.cellRadius r n j) y)) (congrFun he l)
  have hc : m.reach n w + m.cost r n j ≤ m.cellRadius r n j := by
    rw [add_comm,← m.cost_step,cellRadius,add_mul,one_mul]
    exact (m.cost_bound r hn _ hj).trans (le_add_of_nonneg_right hw.le)
  have hs := m.local_start i r B c d a hn j hn' j
    (fun l z hz => hm l z (Metric.closedBall_subset_closedBall hc hz))
  rw [event,Paint.active_iff] at hu ⊢
  obtain ⟨z,hz,h₀⟩ := hu
  refine ⟨z,hz,?_⟩
  have hy : dist z y ≤ w := by unfold y; rw [← hz]; exact (r.tiles j).near z
  have hce : w ≤ m.cellRadius r n j := by
    rw [cellRadius,add_mul,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (mul_pos m.dependency_pos hn).le hw.le)
  rw [← m.local_paint i r B c d a hn j hn' j (x := y) (R := 0) (u := u) (v := v) (z := z)
    (by rw [zero_add]; exact hs) (by rw [zero_add]; exact hy)
    (fun l => hm l z (hy.trans hce))]
  exact h₀

theorem active_factor (hn' : 1 ≤ n) (hj : j < r.k) (t : Fin (r.tiles j).n) :
    let E := testing (m.cellRadius r n j) ((r.tiles j).center t)
    ∃ T : Set (Fin (j+2) → RegionalNoiseSample E), MeasurableSet T ∧
      m.active W φ i r B c d a hn j t =
        (fun ω => parts E (m.data W φ i r j ω)) ⁻¹' T := by
  intro E
  letI : CompactSpace E := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape j) := inferInstance
  letI : PolishSpace (Tape j) := inferInstance
  obtain ⟨T,ht,he⟩ := factor_set (parts_measurable E)
    (m.event_measurable i r B c d a hn j t) (fun _ _ he => m.event_local i r B c d a hn j hn' hj t he)
  exact ⟨T,ht,by rw [m.active_eq,he]; rfl⟩

end Method
end Critical.Shield
