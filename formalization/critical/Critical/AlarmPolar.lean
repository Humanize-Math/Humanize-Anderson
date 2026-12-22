import Critical.AlarmTail
import Critical.MaskResponseMeasurable

/-! A regional approximation of the two-point screened kernel by
polarization on a single Dirichlet ball. The local operator may be
evaluated on any tape, including tapes whose late masks were omitted. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {s w δ ε : ℝ} {S : Set UnitTorus}
  {A H : Hamiltonian} {f g : UnitTorusL2}

namespace Stage

theorem attained (p : Stage a A s δ) (f : UnitTorusL2) :
    Local.trial a A s f ⟨p.R f,p.eqn.inDomain f⟩ = (⟪f,p.R f⟫_ℂ).re := by
  rw [Local.trial,level_eq,show Local.op a A s ⟨p.R f,p.eqn.inDomain f⟩ = f from p.eqn.apply_inverse _]
  change 2*(⟪f,p.R f⟫_ℂ).re - (⟪f,p.R f⟫_ℂ).re = _
  ring

theorem all (p : Stage a A s δ) (hd : 0 < δ) (f : UnitTorusL2) :
    Local.reading a A s Set.univ f = (⟪f,p.R f⟫_ℂ).re/s := by
  refine le_antisymm (p.compression hd _ f) (div_le_div_of_nonneg_right ?_ p.pos.le)
  rw [← p.attained]
  exact Local.test Set.univ f p.pos hd p.lower (.of_forall fun _ h => (h trivial).elim)

theorem local_score (p : Stage a A s δ) (hd : 0 < δ) (he : 0 ≤ ε)
    (h : Local.Ritz a A s ε S Set.univ f) :
    |(⟪f,p.R f⟫_ℂ).re/s - Local.extended a A s (2*δ) S f| ≤ ε := by
  have hh : Screen.Lower a (Screen.form A) s (2*δ/2) := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact p.lower
  rw [Local.extended_eq S f p.pos (by positivity) hh,← p.all hd,
    abs_of_nonneg (sub_nonneg.mpr (Local.monotone S f p.pos hd p.lower (Set.subset_univ _)))]
  exact sub_le_iff_le_add'.mpr (h.compare p.pos hd he p.lower)

theorem near (p : Stage a A s δ) (hd : 0 < δ) {E : ℝ} (hE : 0 ≤ E)
    (h : Local.Ritz a A s (δ*E^2) S Set.univ f) :
    ∃ g : UnitTorusDomain, Screen.Supported g S ∧ ‖(g:UnitTorusL2)-p.R f‖ ≤ s*E := by
  let u : UnitTorusDomain := ⟨p.R f,p.eqn.inDomain f⟩
  have hv : ∃ v, Screen.Supported v S ∧
      (⟪f,p.R f⟫_ℂ).re ≤ Local.trial a A s f v + δ*E^2*s := by
    rw [← p.attained]
    by_cases hz : 0 < Local.trial a A s f u
    · exact h u (.of_forall fun _ h' => (h' trivial).elim) hz
    obtain ⟨v,hv,he⟩ := Local.zero a A s S f
    refine ⟨v,hv,(le_of_not_gt hz).trans ?_⟩
    rw [← he,zero_add]
    exact mul_nonneg (mul_nonneg hd.le (sq_nonneg _)) p.pos.le
  obtain ⟨g,hg,h₁⟩ := hv
  refine ⟨g,hg,le_of_sq_le_sq ?_ (mul_nonneg p.pos.le hE)⟩
  apply le_of_mul_le_mul_left _ (div_pos hd p.pos)
  have he : δ/s*(s*E)^2 = δ*E^2*s := by
    have := p.pos
    field_simp
    ring
  rw [he]
  unfold Local.trial at h₁
  linarith only [h₁,p.square f g]

end Stage

def polarized (a : RealAxis.HeatSymbol) (H : Hamiltonian) (w δ : ℝ)
    (S : Set UnitTorus) (f g : UnitTorusL2) : ℝ :=
  (Local.extended a H (w^2) (2*δ) S (f+g) - Local.extended a H (w^2) (2*δ) S (f-g))/4

theorem polarized.measurable {Z : Type} [MeasurableSpace Z] (b : Sample Z)
    (x : UnitTorus) (R : ℝ) :
    Measurable (fun z => polarized a (b.A z) w δ (testing R x) f g) := by
  have hg : Measurable (fun z : Z => (z,x)) := measurable_id.prodMk measurable_const
  have hm (p : UnitTorusL2) : Measurable (fun z =>
      Local.extended a (b.A z) (w^2) (2*δ) (testing R x) p) := by
    have hh := Local.extended_measurable b a (w^2) (2*δ) R (fun _ => p) measurable_const
    have hi := hh.comp hg
    exact hi
  exact ((hm (f+g)).sub (hm (f-g))).div_const 4

theorem polarized.congr (hh : ∀ u : UnitTorusDomain, Screen.Supported u S →
    Screen.form A u = Screen.form H u) :
    polarized a A w δ S f g = polarized a H w δ S f g := by
  have he (p : UnitTorusL2) :
      Local.extended a A (w^2) (2*δ) S p = Local.extended a H (w^2) (2*δ) S p := by
    apply congrArg sSup
    ext z
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    have hc : Screen.Supported (Local.contract (Local.radius (w^2) (2*δ) p) u) S :=
      Local.supported_smul hu _
    rw [Local.capped,Local.capped,Local.trial,Local.trial,Screen.level,Screen.level,hh _ hc]
  rw [polarized,polarized,he,he]

theorem polarized.bound {B : ℝ} (hd : 0 < δ) (hf : ‖f‖ ≤ B) (hg : ‖g‖ ≤ B) :
    |polarized a A w δ S f g| ≤ B^2/δ := by
  have he {p : UnitTorusL2} (h : ‖p‖ ≤ 2*B) :
      Local.extended a A (w^2) (2*δ) S p ∈ Set.Icc (0:ℝ) (4*(B^2/δ)) := by
    have hh := Local.extended_range S p a A (w^2) (mul_pos (by norm_num : (0:ℝ)<2) hd)
    exact ⟨hh.1, hh.2.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ 2*δ)).trans_eq (by ring))⟩
  have h₁ := he ((norm_add_le f g).trans (by linarith only [hf,hg]))
  have h₂ := he ((norm_sub_le f g).trans (by linarith only [hf,hg]))
  unfold polarized
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩

theorem Medium.polarize (p : Medium a d (w^2) δ) (hd : 0 < δ) (he : 0 ≤ ε)
    (h₁ : Local.Ritz a (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype)
      (w^2) ε S Set.univ (f+g))
    (h₂ : Local.Ritz a (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype)
      (w^2) ε S Set.univ (f-g)) :
    |(⟪p.step.R f,g⟫_ℂ).re/w^2 -
      polarized a (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype) w δ S f g| ≤ ε := by
  have hc : (⟪g,p.step.R f⟫_ℂ).re = (⟪p.step.R f,g⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  have hi : (⟪f+g,p.step.R (f+g)⟫_ℂ).re/(w^2) -
      (⟪f-g,p.step.R (f-g)⟫_ℂ).re/(w^2) = 4*((⟪p.step.R f,g⟫_ℂ).re/w^2) := by
    simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
      Complex.add_re,Complex.sub_re,hc,← p.R_symm f g]
    ring
  have h₃ := abs_le.mp (p.step.local_score hd he h₁)
  have h₄ := abs_le.mp (p.step.local_score hd he h₂)
  unfold polarized
  exact abs_le.mpr ⟨by linarith only [hi,h₃.1,h₄.2,he],by linarith only [hi,h₃.2,h₄.1,he]⟩

end Critical.Shield.Alarm

