import PaperAlignment.VaryCrossPair
import PaperAlignment.VaryEndpointRoute

/-!
Comparison of actual moving- and fixed-matrix records. The terminal clock
error on the moving side is only assumed to tend to zero in the prescribed
window. No agreement of the *bare* terminal masses is used.
-/

noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory Trajectory.Chart
open Trajectory.Body
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance varyCrossRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {Z : ℕ → ℕ → Record.Box}
  {α D u : ℝ} {r : Rules} {ν : Law} {q : Chart} {i : ℕ → Cutoff}

theorem RouteApprox.cross_trace (h : RouteApprox φ W x c Z α r D)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    CrossTrace u Z := by
  let A := max (4*r.accumulated) (clockCost r.accumulated r.δ)
  have hc : clockCost r.accumulated r.δ ≤ A := le_max_right _ _
  have hξ : Tendsto (fun n => atOrigin (x n)) atTop (𝓝 u) :=
    VaryEndpoint.Window.deviation hw
  have he := hξ.sub_const u
  rw [sub_self] at he
  refine ⟨_,A,r.δ,he,(clockCost_pos r.positive r.power).trans_le hc,r.power,?_⟩
  filter_upwards [h,scale_tendsto.eventually (eventually_ge_atTop (16:ℝ))] with j hj hj'
  filter_upwards [hj] with n hn
  obtain ⟨⟨hg,ht⟩,_⟩ := hn
  refine ⟨⟨(Z n j).clock_lower j hj',?_⟩,(coordinates_cube (z := Z n j) hg).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (scale_pos j).le)⟩
  exact (abs_sub_le _ (atOrigin (x n)) u).trans (add_le_add (ht.trans
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (scale_pos j).le _))) le_rfl)

theorem RouteApprox.cross_shadow (h : RouteApprox φ W x c Z α r D)
    (hL : q.L = 2)
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (u : ℝ) :
    let V := Seed.copy W 0
    let S := scheme (q.model φ V) φ V u
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      dist (lawHomeo.symm ν) (S.coarse j (Z n j)) ≤ (D+1)*Real.exp (-α*scale j) := by
  have ht := (lawHomeo.symm.continuous.tendsto ν).comp hν
  filter_upwards [h] with j hj
  filter_upwards [hj,Metric.tendsto_nhds.mp ht _ (Real.exp_pos (-α*scale j))] with n hn hn'
  change dist (lawHomeo.symm ν) (lawHomeo.symm ((q.point j (Z n j)).law φ (Seed.copy W 0))) ≤ _
  rw [copied_law]
  have he (L : ℝ) (hL' : 0 ≤ L) (hl : L = 2) :
      ((Z n j).point j L hL').law φ W = ((Z n j).point j 2 (by norm_num)).law φ W := by
    subst L
    rfl
  rw [Chart.point,he _ _ hL]
  refine (dist_triangle _ (lawHomeo.symm ((x n).law φ W (c n))) _).trans ?_
  rw [dist_comm,add_mul,one_mul,add_comm]
  exact add_le_add hn.2 hn'.le

theorem RouteApprox.cross_choose (h : RouteApprox φ W x c Z α r D)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) (ha : 0 < α)
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν))
    (hi : Tendsto i atTop (Cutoff.approach u))
    (hq : q.SinglePath u) (hL : q.L = 2)
    (hc : (scheme (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u).Approximation)
    (hp : q.CrossPair φ (Seed.copy W 0) i Z) :
    ∃ (s : ℝ) (ι : ℕ → ℕ), StrictMono ι ∧
      Tendsto (fun n => physicalLaw φ (Seed.copy W 0) (i (ι n))
        ((q.plan (i (ι n))).base+(i (ι n)).width*s)) atTop (𝓝 ν) := by
  letI := levyProkhorov_complete Fourier
  let V := Seed.copy W 0
  let S := scheme (q.model φ V) φ V u
  have he := (scale_exp_tendsto ha).const_mul (D+1)
  rw [mul_zero] at he
  obtain ⟨s,ι,hι,ht⟩ := S.cross_choose Record.Box.records.coordinates hc hi he
    (h.cross_shadow hL hν u) (hp.bounds hq hi (h.cross_trace hw))
  refine ⟨s,ι,hι,?_⟩
  have hh := (lawHomeo.continuous.tendsto _).comp ht
  change Tendsto (fun n => lawHomeo (lawHomeo.symm (physicalLaw φ V (i (ι n))
    ((q.plan (i (ι n))).base+(i (ι n)).width*s)))) atTop (𝓝 (lawHomeo (lawHomeo.symm ν))) at hh
  simpa only [Homeomorph.apply_symm_apply] using hh

end Critical.Shield.Method.Vary.MatrixStart
