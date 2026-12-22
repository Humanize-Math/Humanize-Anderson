import PaperAlignment.KineticJoint

/-! Joint approximation in the physical and transformed torus charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionCoreUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)


variable (A : ℕ → Action)

def matched : Submodule ℝ H where
  carrier := {u | Tracked h w (fun n => A n (put h w n u))}
  zero_mem' := by
    simp only [Set.mem_setOf_eq,map_zero]
    simpa only [map_zero] using exact_track h w 0
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq,map_add] at hx hy ⊢
    exact hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq,map_smul] at hx ⊢
    exact hx.smul c

theorem on_core (ha : ∀ n z, ‖A n z‖ ≤ ‖z‖)
    (ht : ∀ u, Tracked h w (fun n => A n (put h w n (source u)))) (f : H) :
    Tracked h w (fun n => A n (put h w n f)) := by
  have hh : Submodule.span ℝ (Set.range source) ≤ matched h w A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact ht u
  have hd : f ∈ (Submodule.span ℝ (Set.range source)).topologicalClosure := by
    rw [source_dense];trivial
  refine tracked_limit _ ?_
  intro ε he
  obtain ⟨g,hg,hg'⟩ := Metric.mem_closure_iff.mp hd ε he
  refine ⟨fun n => A n (put h w n g),hh hg,.of_forall fun n => ?_⟩
  rw [← map_sub,← map_sub]
  rw [dist_eq_norm] at hg'
  exact (ha n _).trans ((put_le _ _ _ _).trans hg'.le)

theorem preserve_of_core (ha : ∀ n z, ‖A n z‖ ≤ ‖z‖)
    (ht : ∀ u, Tracked h w (fun n => A n (put h w n (source u)))) : Preserves h w A := by
  intro x hx
  refine tracked_limit _ ?_
  intro ε he
  obtain ⟨u,hu⟩ := hx ε he
  refine ⟨_,on_core h w A ha ht u,?_⟩
  filter_upwards [hu] with n hn
  rw [← map_sub]
  exact (ha _ _).trans hn

theorem norm_chart (hw : Tendsto (fun n => (w n).L) atTop atTop) (u : H) :
    Tendsto (fun n => ‖(w n).view.adjoint u‖) atTop (𝓝 ‖u‖) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp denseRange_rareWeakPDETest_asLp u (ε/2)
    (half_pos he)
  filter_upwards [eventually_support_subset_rareCenteredOpenCell hw k] with n hn
  have hv := ((w n).real_test k hn).2
  have hl : ‖k.asLp‖ ≤ ‖(w n).view.adjoint k.asLp‖ := by
    have hc := @Shield.Alarm.chart_le (w n).z (w n).L ⟨(w n).lpos⟩
      ((w n).view.adjoint k.asLp)
    exact (congrArg norm hv).symm.trans_le hc
  have hu := (w n).lift_norm u
  rw [Real.dist_eq,abs_lt]
  rw [dist_eq_norm] at hk
  have h₁ := (abs_le.mp (abs_norm_sub_norm_le u k.asLp))
  have h₂ := (abs_le.mp (abs_norm_sub_norm_le ((w n).view.adjoint u)
    ((w n).view.adjoint k.asLp)))
  rw [← map_sub] at h₂
  constructor <;> linarith only [hu,he,hl,hk,h₁,h₂,(w n).lift_norm (u-k.asLp)]

end Transfer
end Critical.Modes.Anisotropic
