import PaperAlignment.VaryOriginDuo
import PaperAlignment.VaryEndpointUniform

/-! The terminal edge is recovered after fixing the lower observation scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory
open Critical.Paths Critical.Dyadic
open scoped FixedMass
set_option maxHeartbeats 650000
variable {v : Chart} {u t : ℝ} {x : ℕ → VaryEndpoint.Frame}
  {c c' : ℕ → ℝ} {Z Z' : ℕ → ℕ → Record.Box}


theorem DuoSteps.difference (h : DuoSteps v x c c' Z Z')
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    {w : ℕ → ℝ} (hwj : ∀ j, Tendsto (fun n =>
      (Z' (τ n) j).reading (v.M j) - (Z (τ n) j).reading (v.M j)) atTop (𝓝 (w j)))
    (hw0 : Tendsto w atTop (𝓝 t)) :
    Tendsto (fun n => (c' (τ n)-c (τ n))/(x (τ n)).i.width) atTop (𝓝 t) := by
  obtain ⟨C,η,ρ,hC,hη,hρ,hs⟩ := h
  let V := fun n => duoV v x c c' Z Z' (τ n)
  let L := fun n => (x (τ n)).i.last
  have hl : Tendsto L atTop atTop := (last (d := x) hw).comp hτ
  have he (j : ℕ) : Tendsto (fun n => V n j) atTop (𝓝 (w j)) := by
    refine (hwj j).congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop j)] with n hn
    exact (if_pos hn).symm
  have hh : ∀ᶠ j in atTop, ∀ᶠ n in atTop, j ≤ L n ∧ MassSteps C η ρ j (L n) (V n) := by
    filter_upwards [hs] with j hj
    exact (hl.eventually (eventually_ge_atTop j)).and (hτ.eventually hj)
  obtain ⟨k,hk,hk'⟩ := ((mass_pair hC hη hρ).and hh).exists
  let R := (1+4*poly C η k)*(|w k|+1)+4*expo C ρ k
  have hb : ∀ᶠ n in atTop, |V n (L n)| ≤ R := by
    filter_upwards [hk',(he k).abs.eventually (ge_mem_nhds (by linarith : |w k| < |w k|+1))]
      with n ⟨hn,hsn⟩ ha
    have := poly_nonneg hC hη k
    exact (hk _ hn _ hsn).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) le_rfl)
  let B := 2*C/(1-2^(-η))*R+2
  have hB : Tendsto (fun j => B * scale j ^ (-η)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp scale_tendsto).const_mul B
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj,hj',hbj,hwj'⟩ := ((critshift hC hη hρ R).and
    (hh.and ((hB.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).and
      (Metric.tendsto_nhds.mp hw0 (ε/3) (by positivity))))).exists
  filter_upwards [hj',hb,Metric.tendsto_nhds.mp (he j) (ε/3) (by positivity)] with n
    ⟨hn,hsn⟩ hbn hen
  have hm : dist (V n (L n)) (V n j) ≤ B * scale j ^ (-η) := by
    rw [dist_comm,Real.dist_eq]
    exact hj _ hn _ hsn hbn
  have heq : V n (L n) = (c' (τ n)-c (τ n))/(x (τ n)).i.width := if_neg (lt_irrefl _)
  rw [← heq]
  change B * scale j ^ (-η) < ε/3 at hbj
  apply lt_of_le_of_lt (dist_triangle _ (V n j) _)
  have he₂ := (dist_triangle (V n j) (w j) t).trans_lt (add_lt_add hen hwj')
  exact (add_lt_add (hm.trans_lt hbj) he₂).trans_le (by linarith only)

end Critical.Shield.Method.Vary.MatrixStart
