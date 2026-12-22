import PaperAlignment.ShapeChordCentered
import PaperAlignment.ShapeSolveEntry

/-! Reduce the entry problem to a single centered signed variance estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Tangent.Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x g K C a b : ℝ} {H : E}
set_option maxHeartbeats 320000



theorem reduce_shape_entry (T : Readings E) {L : ℝ} (hg : 0 < g) (hu : g ≤ 1/100)
    (hK : 0 < K) (hC : 4*C ≤ K) (hk : K*g^2 ≤ 1)
    (hp : |T.m 0 (0,1,0,0)+1| ≤ 1/20)
    (hn : |T.m 0 (0,0,g,0)| ≤ 1/20)
    (hz : ∀ H, |T.m 0 (0,0,0,H)| ≤ 1/20*‖H‖)
    (hm' : |T.b 0 (0,1,0,0)| ≤ 24*g^2)
    (hn' : |T.b 0 (0,0,g,0)-g| ≤ (1/20)*g)
    (hz' : ∀ H, |T.b 0 (0,0,0,H)| ≤ g^2*‖H‖)
    (hscalar : ∀ b H, |b| ≤ g → ‖H‖ ≤ 1 →
      T.m 0 (0,1,0,0) ≠ 0 ∧ |T.m 0 (1,0,b,H)| ≤ L*|T.m 0 (0,1,0,0)|)
    (hkinetic : ∀ a b H, |b| ≤ K*(g^2)^2 → ‖H‖ ≤ K/200*g^2 → T.m 0 (1,a,b,H) = 0 →
      |a| ≤ x ∧ ‖T.z 0 (1,a,b,H)-H‖ ≤ K/200*g^2/2)
    (hs : ∀ a, |a| ≤ x → T.m 0 (1,a,0,0) = 0 →
      |T.b 0 (1,a,0,0)| ≤ C*(g^2)^2) :
    ShapeSolve.Entry T L (K*(g^2)^2) (K/200*g^2) := by
  have hp₀ := (hscalar 0 0 (by simpa using hg.le) (by simp)).1
  refine ⟨by positivity,by positivity,hp₀,?_,?_,
    fun a b H _ hb hH hm => (hkinetic a b H hb hH hm).2⟩
  · intro b H hb hH
    refine (hscalar b H ?_ ?_).2
    · exact hb.trans (by
        rw [show K*(g^2)^2 = K*g^2*g^2 by ring]
        exact (mul_le_of_le_one_left (sq_nonneg _) hk).trans
          (by nlinarith only [hu,hg]))
    · linarith only [hk,hH]
  intro a b H _ hb hH hm
  let a₀ := -T.m 0 (1,0,0,0)/T.m 0 (0,1,0,0)
  have he : T.m 0 (1,a₀,0,0) = 0 := by
    have hh : ((1,a₀,0,0):Velocity E) = (1,0,0,0)+a₀ • (0,1,0,0) := by
      simp [Prod.smul_mk]
    rw [hh,map_add,map_smul,smul_eq_mul]
    unfold a₀
    rw [div_mul_cancel₀ _ hp₀,add_neg_cancel]
  have ha := (hkinetic a₀ 0 0 (by rw [abs_zero]; positivity)
    (by rw [norm_zero]; positivity) he).1
  exact box_variance _ _ hg hu hK.le hC hb hH hp hn (hz H) hm he
    (hs a₀ ha he) hm' hn' (hz' H)

end Critical.Shield.Method.Vary.ShapeGauges
end