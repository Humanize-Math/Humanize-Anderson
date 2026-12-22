import Critical.JointClusterCross

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)

/-- The probability and the response bounds on an open segment suffice for the
row estimates without knowing the endpoint values of the mass readings. -/
theorem marked_rows (hB : 0 < B) (norms : Collar.normalized m) :
    ∀ᶠ j in atTop, ∀ l : ℕ, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (r : Record.Point N q.L),
      scale l ≤ N → N ≤ 2*scale l → matrixCube r.G ((10*s.δ)/256) →
      ∀ {ρ a x ε : ℝ}, 0 ≤ a → |x| ≤ q.L*Real.exp (2*N) →
      0 ≤ ε → matrixCube r.G ε → 512*ε/(5*s.δ)^3 ≤ (scale j)^(-ρ)/16 →
      ∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
        (ht' : 0 < (⌊r.i.length⌋₊:ℝ))
        (h : Response (q.lineOperator φ W d B s m mesh r l hr ht')),
      q.MassCluster φ W d B s m mesh r l hr ht' x ρ (scale j) a →
      q.MassRows φ W d B s m mesh r l hr ht' h x ((1:ℝ)/4*(scale j)^(-ρ)) (scale j) a := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (q.terminal_of_exception φ W d B s m mesh hB)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop 2),eventually_ge_atTop j₀,
    scale_tendsto.eventually m.price_eventually] with j h₁ h₂ h₃ h₄ h₅
  intro l hj hl N r hlow hhi hn ρ a x ε ha hx hε he h₆ hr ht' h hm
  have hlo : scale l ≤ r.i.length := hlow.trans r.size.length.ge
  have htop : scale l ≤ 2*scale j := by
    rw [mul_comm,← scale_succ]
    exact scale_mono hl
  have good := ht (scale l) (h₁.trans (scale_mono hj)) r.i hlo
  have fit := hd (scale l) (h₂.trans (scale_mono hj)) r.i hlo
  have hp : Seed.Principal r.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hn a b).trans (by linarith only [s.small])
  have hA : (1:ℝ) ≤ 1 := le_rfl
  obtain ⟨hu,hv⟩ := hm
  constructor
  · intro c hcx
    refine ⟨(hu c hcx).1,h₀ l (h₄.trans hj) r hlow hhi hn hr ht' h c
      (scale j) a (by linarith only [h₃]) ha ?_⟩
    have hR (z : Space Ω) : resolved (q.lineOperator φ W d B s m mesh r l hr ht' c z) =
        h.R c z := by
      have hi : ∃ T, IsDomainInverse (q.lineOperator φ W d B s m mesh r l hr ht' c z) T :=
        ⟨_,h.inverse c z⟩
      rw [resolved,dif_pos hi,hi.choose_spec.unique (h.inverse c z)]
    rw [show h.u c = fun z =>
      resolved (q.lineOperator φ W d B s m mesh r l hr ht' c z) zeroMode from
      funext (fun z => by rw [hR]; rfl)]
    exact (hu c hcx).2
  filter_upwards [hv] with c hc
  intro hcx
  obtain ⟨h₇,h₈⟩ := hc hcx
  constructor
  · have hh := (q.line_anchor φ W d B s m mesh r l hr ht' h hB fit hp good hn
      hε he c).trans h₆
    have hw : 1 ≤ (N/(d.s.β*scale l))^(1/4:ℝ) := by
      apply Real.one_le_rpow _ (by norm_num)
      rw [le_div_iff₀ (mul_pos s.beta (scale_pos l)),one_mul]
      exact (mul_le_of_le_one_left (scale_pos l).le s.short).trans hlow
    refine (abs_sub_le _ _ _).trans ((add_le_add hh h₇).trans ?_)
    have hs := Real.rpow_nonneg (scale_pos j).le (-ρ)
    have h₉ := mul_le_mul hA hw zero_le_one (zero_le_one.trans hA)
    rw [one_mul] at h₉
    linarith only [mul_le_mul_of_nonneg_right h₉ hs]
  have ht'' : uIoo x r.c ∈ 𝓝[≠] c := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hcx)
  filter_upwards [h₈,ht''] with v hrow hvx
  exact m.rows_of_cluster W φ r.i (mesh l r.i hr) ht' (matrixCube_of_upper r.symm r.cube)
    (add_nonneg q.hL zero_le_one) hB fit hp good norms
    (open_mass r hx (uIoo_subset_uIcc _ _ hcx)).le
    (open_mass r hx (uIoo_subset_uIcc _ _ hvx)).le h₃ (h₅ _ htop) hrow

end Critical.Trajectory.Chart


