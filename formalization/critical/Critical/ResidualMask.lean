import Critical.JointOffForm
import Critical.AlarmAgreement

/-! Local control on all L² vectors of a single realized addition
under a local change of the tape. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance rsMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {β N τ n w R M γ : ℝ} {s : Seed.Setup β} {i : Cutoff} {m : Method s}
  {r : Seed.Mesh s N τ} {B c : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol}
  {hn : 0 < n} {j : ℕ} {u v : Tape j} {x : UnitTorus}
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator


theorem cell_error {Z : Type} [MeasurableSpace Z] {k : ℕ} (p : CellsData Z k)
    {u v : Z} {η : ℝ} {f : H} (hf : Inside f x R) (_he : 0 ≤ η)
    (hp : ∀ z ∈ testing R x, |p.m u z - p.m v z| ≤ η) :
    ‖p.K (fun _ => true) u f-p.K (fun _ => true) v f‖ ≤ η*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf,p.apply_ae (fun _ => true) u f,p.apply_ae (fun _ => true) v f,
    Lp.coeFn_sub (p.K (fun _ => true) u f) (p.K (fun _ => true) v f)] with z hz hu hv hs
  rw [hs,Pi.sub_apply,hu,hv,if_pos rfl,if_pos rfl,← sub_mul,norm_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  by_cases hh : z ∈ testing R x
  · exact mul_le_mul_of_nonneg_right (hp z hh) (norm_nonneg _)
  · rw [hz hh,norm_zero,mul_zero,mul_zero]

theorem local_update {f : H} {η : ℝ} (k : ℕ) (hf : Inside f x R) (he : 0 ≤ η)
    (hp : ∀ z ∈ testing (R + Real.sqrt (r.t (k+1))) x,
      |(m.panel i r B c d a hn j k).m u z - (m.panel i r B c d a hn j k).m v z| ≤ η) :
    let l := m.staged i r B c d a hn j k
    ‖l.U (fun _ => true) u f-l.U (fun _ => true) v f‖ ≤
      s.M/r.t (k+1)*(η*‖f‖) := by
  intro l
  let p := m.panel i r B c d a hn j k
  let w := Real.sqrt (r.t (k+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have ht : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
  have hs : MeasurableSet (testing R x) := measurableSet_closedBall
  have hh : MeasurableSet (testing (R+w) x) := measurableSet_closedBall
  have hg : Inside (l.Φ f) x (R+w) := (ht.spread hs hh (by
    intro z hz y hy
    have hz' : R+w < dist z x := lt_of_not_ge hz
    have hy' : dist y x ≤ R := hy
    change w/10 ≤ dist z y
    linarith only [dist_triangle z y x,hz',hy',hw])).vanish f hf
  have hc : ‖l.Φ‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos (r.pos (k+1)) (sq_pos_of_pos hn))
      (by positivity : 0 < Real.sqrt (r.t (k+1))/20) (χ_measurable _) (χ_range _)
      (χ_inner (r.pos _))).contract
  have ha : ‖l.Φ.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map];exact hc
  let Y (u : Tape j) := p.K (fun _ => true) u (l.Φ f)
  let t := s.M/r.t (k+1)
  have ht' : 0 ≤ t := div_nonneg s.nonneg (r.pos _).le
  change ‖(t:ℂ) • l.Φ.adjoint (Y u) - (t:ℂ) • l.Φ.adjoint (Y v)‖ ≤ t*_
  rw [← smul_sub,← map_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht']
  refine mul_le_mul_of_nonneg_left ((l.Φ.adjoint.le_of_opNorm_le ha _).trans ?_) ht'
  rw [one_mul]
  exact (cell_error p hg he hp).trans
    (mul_le_mul_of_nonneg_left ((l.Φ.le_of_opNorm_le hc f).trans_eq (one_mul _)) he)

end Critical.Shield.Alarm.OffBall.Collar
