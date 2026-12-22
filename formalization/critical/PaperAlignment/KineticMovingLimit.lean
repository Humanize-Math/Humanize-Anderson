import PaperAlignment.KineticMovingTest
import Critical.AlarmCorrectionTests

/-! Second-order term in the moving chart for a variable kinetic matrix. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingPrincipalLimitUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


open TestingScale
variable {u : ℕ → UnitTorusDomain}

open Transfer

variable {G : KineticMatrix}

theorem moving_smooth (d : TestingScale w) {g : ℕ → H} {f : H}
    (ht : Tendsto g atTop (𝓝 f)) :
    Tendsto (fun i => d.S i ((w i.2).view.adjoint (g i.2)) - (w i.2).view.adjoint f)
      rareIteratedLimit (𝓝 0) := by
  have hh := ht.comp iterated_second
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hh).add (d.remove_all f).norm
  rw [norm_zero,add_zero] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (d.S i ((w i.2).view.adjoint f)) _).trans
    (add_le_add ?_ le_rfl)
  rw [← map_sub,← map_sub]
  exact (d.contract i _).trans ((w i.2).lift_norm _)

theorem kinetic_pair (d : TestingScale w) (hg : ∀ n, matrixCube (A n) (1/8))
    (hn : Tendsto A atTop (𝓝 G)) (ha : ∀ n, (w n).a = matrixHeat (A n) (hg n))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ C)
    (hw : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ))
    (k : RareWeakPDETest) :
    Tendsto (fun i => (w i.2).t * (⟪d.test k i,(w i.2).a.D (u i.2)⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪image G k,v⟫_ℝ) := by
  let y (i : ℕ × ℕ) := (w i.2).view.adjoint (image G k)
  have ht := (moving_smooth d (kinetic_continuous d hn k)).norm.mul_const C
  rw [norm_zero,zero_mul] at ht
  have hh : Tendsto (fun i => (⟪y i,(u i.2:UnitTorusL2)⟫_ℂ).re) rareIteratedLimit
      (𝓝 ⟪image G k,v⟫_ℝ) := by
    simp only [y,Window.lift_pair]
    exact (hw (image G k)).comp iterated_second
  refine hh.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((iterated_second.eventually ((d.ready k).and
      (eventually_support_subset_rareCenteredOpenCell d.period k))).mono fun i hi => ?_) ht)
  obtain ⟨⟨q,hq,_,_,_⟩,hs⟩ := hi
  rw [dist_comm,TestingScale.test,← hq,TestingScale.S,smooth_move,← re_scaled,
    ← LinearMapClass.map_smul_of_tower,ha,kinetic_test _ _ k hs q hq]
  exact (dist_re _ _ _).trans (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _))

end Critical.Modes.Anisotropic
