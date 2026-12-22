import PaperAlignment.ShapeBubblePiece
import PaperAlignment.ShapePolygon

/-! Matching the physical clock and the mesh convention, including the
two endpoint mollifier records whose support bounds need not agree
with those of the interpolated segment. -/
noncomputable section
namespace Critical.Shape.Mesh
open Filter MeasureTheory Set PAM4D FixedMass Modes
open TwoLoop.Return.FinitePart TwoLoop.Return.FinitePart.Mixing
open scoped Topology ContDiff
set_option maxHeartbeats 650000
variable (m n : UnitTorusMollifier) (a : Mesh)

def charge (i : Cutoff) : ℝ := i.strength^2 / i.length

theorem charge_eq (i : Cutoff) (G : KineticMatrix) :
    VaryEndpoint.clock i G = y G (charge i) := by
  rw [VaryEndpoint.clock,Cutoff.y,y,charge,TwoLoop.Return.d₀]
  have hl := i.length_pos
  have hp := i.coupling_pos
  field_simp
  ring

theorem mix_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (mix m n t).φ = (along m n t).φ := by
  rw [along_eq m n ht]
  by_cases h : t ≤ 0
  · have he := le_antisymm h ht.1
    subst t
    funext x
    norm_num [mix,TwoLoop.Return.FinitePart.segment]
  by_cases h' : 1 ≤ t
  · have he := le_antisymm ht.2 h'
    subst t
    funext x
    norm_num [mix,TwoLoop.Return.FinitePart.segment]
  simp only [mix,dif_neg h,dif_neg h']

theorem mix_value {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    correction (mix m n t) = C (along m n t) origin := by
  have he : B (mix m n t) origin = B (along m n t) origin := by
    refine tendsto_nhds_unique (B_limit _ origin_mem) ((B_limit _ origin_mem).congr ?_)
    intro ℓ
    simp only [bubble,TwoLoop.Return.spectrum,TwoLoop.Return.transform,
      TwoLoop.Return.twisted,mix_eq m n ht]
  rw [correction,Trajectory.paperCoefficient,Function.comp_apply,Trajectory.clockMatrix_zero,
    C,C,he]

theorem mesh_total {l : ℕ} (hl : (l:ℝ)/a.steps ∈ Icc (0:ℝ) 1) :
    a.total m n l = y (a.p l).G (charge (a.p l).i) + C (along m n (l/a.steps : ℝ)) origin := by
  rw [total,shape,charge_eq,mix_value m n hl]

theorem matrix_piece {L ℓ E u v R : ℝ} {g : ℝ → KineticMatrix} {p : ℝ → ℝ}
    (hm : Motion m n L ℓ E u v g p) (hℓ : 4 ≤ ℓ) (hE : 0 ≤ E)
    (hp : ∀ t ∈ Ioo u v, p t ≤ R) (i j : Fin 4) :
    |g v i j - g u i j| ≤ R * (8+E) * (v-u) := by
  have hc : Continuous (fun G : KineticMatrix => G i j) := by fun_prop
  refine piece_cost hm.ordered (hc.comp_continuousOn hm.kinetic) ?_
  intro t ht
  obtain ⟨h₁,Q,H,w,_,hQ,hH,_,hg,_⟩ := hm.variation t ht
  have hi : Q ∈ interior := by
    rw [TwoLoop.Return.FinitePart.interior,Metric.mem_ball,dist_eq_norm]
    exact (norm_entries hQ).trans_lt (one_div_lt_one_div_of_lt (by norm_num)
      (lt_of_lt_of_le (by norm_num : (32:ℝ) < 4^3) (pow_le_pow_left₀ (by norm_num) hℓ 3)))
  have hs := hm.positive t (Ioo_subset_Icc_self ht)
  refine ⟨_,hH i j,?_⟩
  have hb : |p t * angular m n h₁ Q i j| ≤ p t * 8 := by
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (angular_bound m n h₁ hi i j) hs.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp t ht) (by positivity : 0 ≤ 8+E))
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hb,abs_le.mp (hg i j)],
    by linarith only [abs_le.mp hb,abs_le.mp (hg i j)]⟩

end Critical.Shape.Mesh
end
