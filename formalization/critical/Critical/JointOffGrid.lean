import Critical.JointOffAverage
import FixedMass.PhysicalNonlinearMeshColour

/-! Localise a full array of tape observables. A single conditional
average per coarse cube has the same mean as the original variable,
and the enlarged reading regions are disjoint within each colour. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {β N τ R e : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s) (i : Cutoff)
  (r : Seed.Mesh s N τ) {j n b : ℕ}

abbrev Cubes (n : ℕ) := Fin 4 → Fin n

def viewCell (j : ℕ) (u : Cubes n) (R : ℝ) (z : Space Ω) :=
  completeAt j (unitCoarseGridCentre n u) R (m.data W φ i r j z)

theorem grid_independent (hj : j < r.k) (hn : 0 < n) (hr : 0 < R)
    (hb : 2*(2*R + m.padding φ i r j) ≤ (b:ℝ)/(n:ℝ))
    (Y : Cubes n → Tape j → ℝ) (hy : ∀ u, Measurable (Y u)) :
    ∃ c : Cubes n → Fin ((2*b+1)^4), ∀ k,
      iIndepFun (fun u : {u // c u = k} => Y u.1 ∘ viewCell W φ m i r j u.1 R)
        (supply P) := by
  obtain ⟨c,hc⟩ := exists_unitScreeningGrid_colouring hn b
  refine ⟨c,fun k => ?_⟩
  let I := {u // c u = k}
  let x (u : I) := unitCoarseGridCentre n u.1
  let A (u : I) := testing (2*R) (x u)
  let U (u : I) := testing (2*R + m.padding φ i r j) (x u)
  let X (u : I) := Y u.1 ∘ completeAt j (x u) R
  have hh (u : I) : Measurable (X u) := (hy _).comp (completeAt_measurable _ _ _)
  refine separated_groups W φ i m r j hj A U (fun _ => Metric.isClosed_closedBall.isCompact)
    ?_ ?_ X hh ?_
  · intro u y h z hz
    exact (dist_triangle z y (x u)).trans ((add_le_add (Metric.mem_closedBall.mp hz)
      (Metric.mem_closedBall.mp h)).trans_eq (add_comm _ _))
  · intro u v huv
    have h : (b:ℝ)/(n:ℝ) < dist (x u) (x v) := by
      unfold x
      rw [dist_unitCoarseGridCentre_eq_screeningGridCentre hn]
      exact hc u.1 v.1 (fun h => huv (Subtype.ext h)) (u.2.trans v.2.symm)
    apply Set.disjoint_left.mpr
    intro z hz hv
    have he := (dist_triangle (x u) z (x v)).trans (add_le_add
      ((dist_comm _ _).trans_le (Metric.mem_closedBall.mp hz)) (Metric.mem_closedBall.mp hv))
    linarith only [he,h,hb]
  · intro u z z' hz
    have h : parts (testing (2*R) (x u)) z = parts (testing (2*R) (x u)) z' :=
      funext fun a => ContinuousMap.ext fun t => hz a t.val t.property
    exact congrArg (Y u.1) (completeAt_local j (x u) hr z z' h)

theorem local_cells (hj : j < r.k) (hn : 0 < n) (hr : 0 < R)
    (hb : 2*(2*R + m.padding φ i r j) ≤ (b:ℝ)/(n:ℝ))
    (F : Cubes n → Tape j → ℝ) (hf : ∀ u, Measurable (F u))
    (hp : ∀ u (p : ℕ), Integrable
      (fun z => |F u (m.data W φ i r j z)|^p) (supply P))
    (hd : ∀ u, ∀ x y : Tape j, (∀ a, ∀ z ∈ testing R (unitCoarseGridCentre n u),
       (x a z).re = (y a z).re) → |F u x - F u y| ≤ e) :
    let T := m.data W φ i r j
    let μ := supply P
    ∃ (c : Cubes n → Fin ((2*b+1)^4)) (G : Cubes n → Space Ω → ℝ),
      (∀ k, iIndepFun (fun u : {u // c u = k} => G u.1) μ) ∧
      (∀ u, Measurable (G u)) ∧
      (∀ u, (∫ z, G u z ∂μ) = ∫ z, F u (T z) ∂μ) ∧
      (∀ᵐ z ∂μ, ∀ u, |F u (T z) - G u z| ≤ 2*e) ∧
      (∀ u (p : ℕ), Integrable (fun z => |G u z|^p) μ ∧
        (∫ z, |G u z|^p ∂μ) ≤ ∫ z, |F u (T z)|^p ∂μ) := by
  intro T μ
  have hv (u : Cubes n) : Measurable (viewCell W φ m i r j u R) :=
    (completeAt_measurable _ _ _).comp (m.data_measurable W φ i r j)
  have he (u : Cubes n) (z : Space Ω) : |F u (T z)-F u (viewCell W φ m i r j u R z)| ≤ e := by
    refine hd u _ _ ?_
    intro a y hy
    exact congrArg (fun f : RegionalNoiseSample (testing R (unitCoarseGridCentre n u)) =>
      f ⟨y,hy⟩) (congrFun (completeAt_inside j _ hr (T z)).symm a)
  choose Y hy hy₀ hy₁ hy₂ using fun u : Cubes n =>
    average (μ := μ) (hv u) ((hf u).comp (m.data_measurable W φ i r j))
      (hp u) (F u) (hf u) (he u)
  obtain ⟨c,hc⟩ := grid_independent W φ m i r hj hn hr hb Y hy
  exact ⟨c,fun u => Y u ∘ viewCell W φ m i r j u R,hc,
    fun u => (hy u).comp (hv u),hy₀,ae_all_iff.mpr hy₁,hy₂⟩

end Critical.Shield.Alarm.OffBall
