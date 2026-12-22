import Critical.JointRowCross
import Critical.JointRowProbability
import Critical.JointExceptional
import Critical.JointFrozen

/-! Interior tests on a mass interval use the anisotropic response
of the physical Hamiltonian. At the measuring radius the identity
correction, its actual inverse, and all required moments are recovered
from the spectral gap and high probability estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))

def MassCluster (x ρ S a : ℝ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let y := p.i.y*Real.sqrt p.G.det/N-1
  let hg := matrixCube_of_upper p.symm p.cube
  let A := q.lineOperator φ W d B s m mesh p j hr hn
  (∀ c ∈ uIoo x p.c, Alarm.Numbers W φ m (q.L+1) B (scale j) p.i c y hg ∧
    (supply P).real {z | (K^2*S^a)^2/2 < fourth (resolved (A c z) zeroMode)} ≤
      Real.exp (-80*scale j)) ∧
  ∀ᵐ c : ℝ, c ∈ uIoo x p.c →
    |q.anchor φ W d B s m mesh p j hr hn c - w| ≤ S^(-ρ)/16 ∧
    ∀ᶠ v : ℝ in 𝓝[≠] c, m.RegularRows W φ p.i (mesh j p.i hr) hn hg c v S a

private theorem anchor_cost {ρ C δ : ℝ} (hr : ρ < 1) :
    ∀ᶠ S : ℝ in atTop, 512*(C/S)/(5*δ)^3 ≤ S^(-ρ)/16 := by
  have h := tendsto_rpow_atTop (sub_pos.mpr hr)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    h.eventually (eventually_ge_atTop (16*512*C/(5*δ)^3))] with x hx hh
  rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one] at hh
  rw [show 16*512*C/(5*δ)^3 = 16*(512*C/(5*δ)^3) by ring] at hh
  rw [show 512*(C/x)/(5*δ)^3 = (512*C/(5*δ)^3)/x by ring,div_le_iff₀ hx]
  linarith only [hh]

variable (align : ℕ → Record.Box → Record.Box → ℝ)

def ClusterCross (p z : ℕ → Record.Box) (k l : ℕ) (ρ A N σ a : ℝ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ)),
    q.MassCluster φ W d B s m mesh r l hr hn x ρ N a) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

def ClusterReduction (j : ℕ) (C ρ : ℝ) : Prop :=
  ∀ (p z : ℕ → Record.Box) (k l : ℕ), j ≤ l → l ≤ k → k ≤ j+1 →
    matrixCube (z k).matrix ((10*s.δ)/256) →
    matrixCube (z k).matrix (C/scale k) →
    |align k (p k) (z k)| ≤ q.L*Real.exp (2*scale k) →
    ∀ A σ a : ℝ, 1 ≤ A → 0 ≤ a →
      q.ClusterCross φ W d B s m mesh align p z k l ρ A (scale j) σ a →
      q.RowCross φ W d B s m mesh align p z k l (A/4*scale j^(-ρ)) A (scale j) σ a

theorem cluster_reduction (hB : 0 < B) (norms : Collar.normalized m) {C ρ : ℝ}
    (hC : 0 < C) (hρ : ρ < 1) :
    ∀ᶠ j in atTop, q.ClusterReduction φ W d B s m mesh align j C ρ := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (q.terminal_of_exception φ W d B s m mesh hB)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop 2),eventually_ge_atTop j₀,
    scale_tendsto.eventually m.price_eventually,
    scale_tendsto.eventually (anchor_cost (C := C) (δ := s.δ) hρ)]
    with j h₁ h₂ h₃ h₄ h₅ h₆
  intro p z k l hj hl hk hn hc hx A σ a hA ha hm
  let r := q.point k (z k)
  let x := align k (p k) (z k)
  have hlo : scale l ≤ r.i.length := (scale_mono hl).trans r.size.length.ge
  have hhi : scale k ≤ 2*scale l := by
    rw [mul_comm,← scale_succ]
    exact scale_mono (hk.trans (Nat.succ_le_succ hj))
  have htop : scale l ≤ 2*scale j := by
    rw [mul_comm,← scale_succ]
    exact scale_mono (hl.trans hk)
  have good := ht (scale l) (h₁.trans (scale_mono hj)) r.i hlo
  have fit := hd (scale l) (h₂.trans (scale_mono hj)) r.i hlo
  have hp : Seed.Principal r.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hn a b).trans (by linarith only [s.small])
  have he : matrixCube r.G (C/scale j) := by
    intro a b
    exact (hc a b).trans (div_le_div_of_nonneg_left hC.le (scale_pos j)
      (scale_mono (hj.trans hl)))
  refine ⟨?_,hm.2⟩
  intro hr ht' h
  obtain ⟨hu,hv⟩ := hm.1 hr ht'
  constructor
  · intro c hcx
    refine ⟨(hu c hcx).1,h₀ l (h₄.trans hj) r (scale_mono hl) hhi hn hr ht' h c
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
      (div_pos hC (scale_pos j)).le he c).trans h₆
    have hw : 1 ≤ (scale k/(d.s.β*scale l))^(1/4:ℝ) := by
      apply Real.one_le_rpow _ (by norm_num)
      rw [le_div_iff₀ (mul_pos s.beta (scale_pos l)),one_mul]
      exact (mul_le_of_le_one_left (scale_pos l).le s.short).trans (scale_mono hl)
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
