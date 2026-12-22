import Critical.JointHistoryCross

/-! A measurement at either adjacent observation radius can use the
original cutoff as well as a dyadic record. N is the actual logarithmic
cutoff length. It need not be a dyadic number. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)

private theorem matrix_cost {ρ C δ : ℝ} (hr : ρ < 1) :
    ∀ᶠ S : ℝ in atTop, 512*(C/S)/(5*δ)^3 ≤ S^(-ρ)/16 := by
  have h := tendsto_rpow_atTop (sub_pos.mpr hr)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    h.eventually (eventually_ge_atTop (16*512*C/(5*δ)^3))] with x hx hh
  rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one] at hh
  rw [show 16*512*C/(5*δ)^3 = 16*(512*C/(5*δ)^3) by ring] at hh
  rw [show 512*(C/x)/(5*δ)^3 = (512*C/(5*δ)^3)/x by ring,div_le_iff₀ hx]
  linarith only [hh]

def HistoryReduction (j : ℕ) (C D ρ a : ℝ) (J : ℕ) : Prop :=
  ∀ l, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (p : Record.Point N q.L),
    scale l ≤ N → N ≤ 2*scale l → matrixCube p.G ((10*s.δ)/256) →
    matrixCube p.G (D/scale j) → ∀ {x : ℝ}, |x| ≤ q.L*Real.exp (2*N) →
    ∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B p.i)))
      (hn : 0 < (⌊p.i.length⌋₊:ℝ))
      (h : Response (q.lineOperator φ W d B s m mesh p l hr hn)),
      q.MassHistory φ W d B s m mesh p l hr hn x ρ (scale j) a J →
      q.MassRows φ W d B s m mesh p l hr hn h x (C/7*scale j^(-ρ)) (scale j) a

theorem history_reduction (hB : 0 < B) (profiles : m.Profiles) (norms : Collar.normalized m)
    {C D ρ a : ℝ} {J : ℕ} (hC : 7 ≤ C) (hD : 0 < D) (hρ : ρ < 1)
    (ha : Ladder.price (2*J) ≤ a) :
    ∀ᶠ j in atTop, q.HistoryReduction φ W d B s m mesh j C D ρ a J := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D₀,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (q.terminal_of_exception φ W d B s m mesh hB)
  obtain ⟨U,hU⟩ := eventually_atTop.mp (m.compressed W φ profiles (2*J))
  have ha₀ : 0 ≤ a := le_trans (by unfold Ladder.price; positivity) ha
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D₀),
    scale_tendsto.eventually (eventually_ge_atTop 2),eventually_ge_atTop j₀,
    scale_tendsto.eventually m.price_eventually,
    scale_tendsto.eventually (matrix_cost (C := D) (δ := s.δ) hρ),
    scale_tendsto.eventually (eventually_ge_atTop U)] with j h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro l hj hl N p hlo hhi hn he x hx hr ht' h hm
  have htop : scale l ≤ 2*scale j := by
    rw [mul_comm,← scale_succ]
    exact scale_mono hl
  have good := ht (scale l) (h₁.trans (scale_mono hj)) p.i (hlo.trans p.size.length.ge)
  have fit := hd (scale l) (h₂.trans (scale_mono hj)) p.i (hlo.trans p.size.length.ge)
  have hp : Seed.Principal p.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hn a b).trans (by linarith only [s.small])
  obtain ⟨hu,hv⟩ := q.cluster_mass φ W d B s m mesh p l hr ht'
    (hU _ (h₇.trans (scale_mono hj))) hx hB hlo (scale_pos j) (scale_mono hj) hp ha hm
  constructor
  · intro c hcx
    refine ⟨(hu c hcx).1,h₀ l (h₄.trans hj) p hlo hhi hn hr ht' h c
      (scale j) a (by linarith only [h₃]) ha₀ ?_⟩
    have hR (z : Space Ω) : resolved (q.lineOperator φ W d B s m mesh p l hr ht' c z) =
        h.R c z := by
      have hi : ∃ T, IsDomainInverse (q.lineOperator φ W d B s m mesh p l hr ht' c z) T :=
        ⟨_,h.inverse c z⟩
      rw [resolved,dif_pos hi,hi.choose_spec.unique (h.inverse c z)]
    rw [show h.u c = fun z =>
      resolved (q.lineOperator φ W d B s m mesh p l hr ht' c z) zeroMode from
      funext (fun z => by rw [hR]; rfl)]
    exact (hu c hcx).2
  filter_upwards [hv] with c hc
  intro hcx
  obtain ⟨h₈,h₉⟩ := hc hcx
  constructor
  · have hh := (q.line_anchor φ W d B s m mesh p l hr ht' h hB fit hp good hn
      (div_pos hD (scale_pos j)).le he c).trans h₆
    have hw : 1 ≤ (N/(d.s.β*scale l))^(1/4:ℝ) := by
      apply Real.one_le_rpow _ (by norm_num)
      rw [le_div_iff₀ (mul_pos s.beta (scale_pos l)),one_mul]
      exact (mul_le_of_le_one_left (scale_pos l).le s.short).trans hlo
    refine (abs_sub_le _ _ _).trans ((add_le_add hh h₈).trans ?_)
    have hs := Real.rpow_nonneg (scale_pos j).le (-ρ)
    have h₁₀ := one_le_mul_of_one_le_of_one_le (by linarith only [hC] : 1 ≤ C/7) hw
    linarith only [hs,mul_le_mul_of_nonneg_right h₁₀ hs]
  have ht'' : uIoo x p.c ∈ 𝓝[≠] c := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hcx)
  filter_upwards [h₉,ht''] with v hrow hvx
  exact m.rows_of_cluster W φ p.i (mesh l p.i hr) ht' (matrixCube_of_upper p.symm p.cube)
    (add_nonneg q.hL zero_le_one) hB fit hp good norms
    (open_mass p hx (uIoo_subset_uIcc _ _ hcx)).le
    (open_mass p hx (uIoo_subset_uIcc _ _ hvx)).le h₃ (h₅ _ htop) hrow

end Critical.Trajectory.Chart
