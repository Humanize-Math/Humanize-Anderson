import Critical.MaskedLevel
import Critical.ScreenCount
import Critical.GapComparison
import Critical.GapRandom

/-! Spectral counts for the fully inserted, possibly anisotropic, operator.
A lower ellipticity bound compares the anisotropic correction at time 2s
with the isotropic correction at s. Positivity propagates the former bound
to the endpoint. The counting grid can therefore be refined independently
of the insertion times, with the endpoint operator held fixed. -/
noncomputable section
namespace Critical.Modes.Sample
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The gap parameter of the counting grid is one tenth of the physical
gap parameter. Neither the eigenvectors nor the eigenvalues occur here. -/
structure Ending (d : Sample Ω) (ω : Ω) (D δ B : ℝ) where
  a : RealAxis.HeatSymbol
  last : ℕ
  t : ℕ → ℝ
  A : ℕ → Hamiltonian
  evolution : Screen.Evolution a (fun i => Screen.form (A i)) t (10*δ) last
  endpoint : A last = d.A ω
  endtime : t last ≤ 1
  final : δ/t last ≤ D
  potential : ‖d.V ω‖ ≤ B/t 0

namespace Ending

private theorem grid {x y δ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hd : 0 < δ) :
    ∃ (n : ℕ) (s : ℕ → ℝ), s 0 = x ∧ s n = y ∧
      (∀ j, x ≤ s j ∧ s j ≤ y) ∧
      ∀ j, s j ≤ s (j+1) ∧ s (j+1) ≤ (1+δ/2)*s j := by
  let c := δ/2*x
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n,hn⟩ := exists_nat_ge ((y-x)/c)
  let s (j : ℕ) := min y (x + (j:ℝ)*c)
  have he (j) : x ≤ s j := le_min hxy (le_add_of_nonneg_right (by positivity))
  refine ⟨n,s,by simp [s,min_eq_right hxy],min_eq_left ?_,
    fun j => ⟨he j,min_le_left _ _⟩,fun j => ⟨?_,?_⟩⟩
  · linarith only [(div_le_iff₀ hc).mp hn]
  · unfold s
    rw [Nat.cast_succ]
    exact min_le_min le_rfl (by linarith only [hc])
  · have hh : s (j+1) ≤ s j + c := by
      unfold s
      rw [Nat.cast_succ]
      rcases le_total y (x + (j:ℝ)*c) with hu | hu
      · rw [min_eq_left hu]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hc.le)
      · rw [min_eq_right hu]
        exact (min_le_right _ _).trans_eq (by ring)
    have hm : c ≤ δ/2*s j := mul_le_mul_of_nonneg_left (he j) (by positivity)
    linarith only [hh,hm]

private theorem compare (a : RealAxis.HeatSymbol) {s : ℝ} (hs : 0 < s) (u : UnitTorusL2) :
    (⟪Screen.corr a (2*s) u,u⟫_ℂ).re ≤
      (⟪u,freeCorrection 1 s zero_lt_one hs u⟫_ℂ).re := by
  rw [← Screen.corr_iso hs,← inner_conj_symm u (Screen.corr Screen.iso s u),Complex.conj_re]
  have ht : 0 < 2*s := by positivity
  refine hasSum_le (fun k => ?_) (Screen.corr_sum a ht u) (Screen.corr_sum Screen.iso hs u)
  have h := Screen.corr_rescale ht (massiveFrequency_pos zero_lt_one k)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (show (1:ℝ)/2*massiveFrequency 1 k ≤ a.ω k by linarith only [a.lower k])
  rw [show 2*s*(1/2) = s by ring] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

variable {d : Sample Ω} {ω : Ω} {D δ B : ℝ} (h : Ending d ω D δ B)

include h in
theorem pos : 0 < δ := by linarith only [h.evolution.hd]

private theorem cover {r : ℝ} (hr : h.t 0 ≤ r) {i : ℕ} (hi : i ≤ h.last) (hi' : r ≤ h.t i) :
    ∃ k ≤ i, h.t k ≤ r ∧ r ≤ (1+10*δ/2)*h.t k := by
  induction i with
  | zero =>
    refine ⟨0,le_rfl,hr,hi'.trans (le_mul_of_one_le_left (h.evolution.ht 0).le ?_)⟩
    linarith only [h.evolution.hd]
  | succ i ih =>
    rcases le_total r (h.t i) with hr' | hr'
    · obtain ⟨k,hk,h₁,h₂⟩ := ih (Nat.le_of_succ_le hi) hr'
      exact ⟨k,Nat.le_succ_of_le hk,h₁,h₂⟩
    · exact ⟨i,Nat.le_succ i,hr',hi'.trans (h.evolution.times i hi).2⟩

/-- After all positive insertions the isotropic corrected form bounds all
vectors at every counting time, including between insertion times. -/
theorem lower {s : ℝ} (hs : 0 < s) (hl : h.t 0 ≤ 2*s) (hu : 2*s ≤ h.t h.last)
    (f : UnitTorusDomain) :
    5*δ/s*Screen.mass f ≤ Screen.energy (ScreenCount.perturbation (d.A ω)) hs f := by
  obtain ⟨k,hk,h₁,h₂⟩ := h.cover hl le_rfl hu
  have hg := h.evolution.at_radius hk h₁ h₂ f
  have hm := h.evolution.increase hk le_rfl f
  change Screen.form (h.A k) f ≤ Screen.form (h.A h.last) f at hm
  rw [h.endpoint] at hm
  rw [ScreenCount.energy_eq,← inner_conj_symm (f:UnitTorusL2) (d.A ω f),Complex.conj_re,
    show 5*δ/s = 10*δ/(2*s) by ring]
  exact hg.trans (add_le_add hm (compare h.a hs _))

private theorem relative (f : UnitTorusDomain) :
    ‖d.A ω f - torusFreeGenerator 1 f‖ ≤
      3/4 * ‖torusFreeGenerator 1 f‖ + B / (h.t 0/2) * ‖(f:UnitTorusL2)‖ := by
  have hp := h.potential
  have hv : ‖d.V ω‖ ≤ B/(h.t 0/2) := by
    rw [show B/(h.t 0/2) = 2*(B/h.t 0) by ring]
    linarith only [hp,norm_nonneg (d.V ω)]
  rw [d.apply,add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add
    ((d.ref.near f).trans (by linarith only [norm_nonneg (torusFreeGenerator 1 f)]))
    (((d.V ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))))

include h in
private theorem witness : Nonempty (ScreenCount.Data (d.basis ω) (d.energy ω) D δ B) := by
  have ht : h.t 0 ≤ h.t h.last := by
    suffices ∀ i ≤ h.last, h.t 0 ≤ h.t i from this _ le_rfl
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (Nat.le_of_succ_le hi)).trans (h.evolution.times i hi).1
  obtain ⟨n,s,hs,hend,hr,hstep⟩ := grid (half_pos (h.evolution.ht 0))
    (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2)) h.pos
  have hp (i) : 0 < s i := (half_pos (h.evolution.ht 0)).trans_le (hr i).1
  have hlow i := h.lower (hp i) (by linarith only [(hr i).1]) (by linarith only [(hr i).2])
  refine ⟨{ last := n
            t := s
            A := fun _ => d.A ω
            chain := ⟨hp,?_,?_⟩
            small := by linarith only [h.evolution.small]
            endtime := by rw [hend]; linarith only [h.endtime]
            final := by rw [hend, show 2*(h.t h.last/2) = h.t h.last by ring]; exact h.final
            positive := fun _ _ _ => le_rfl
            relative := by rw [hs]; exact h.relative
            mem := d.mem ω
            eig := d.eig ω }⟩
  · intro f
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith only [h.pos] : 3*δ ≤ 5*δ) (hp 0).le) (Screen.mass_nn _)).trans (hlow 0 f)
  · intro i _
    refine ⟨(hstep i).1,(hstep i).2,?_⟩
    intro f
    refine ⟨1,fun _ => f,by simp,?_,?_⟩
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
      exact sub_le_self _ (mul_nonneg (div_nonneg h.pos.le (hp _).le) (Screen.mass_nn _))
    · intro _
      exact ⟨le_rfl,fun hlt => (not_lt_of_ge (hlow (i+1) f) hlt).elim⟩

/-- The extra counting times serve only to sample the gap at the
endpoint. In particular no hypothetical masks at those times are used. -/
def data (h : Ending d ω D δ B) : ScreenCount.Data (d.basis ω) (d.energy ω) D δ B := h.witness.some

end Ending
end Critical.Modes.Sample
