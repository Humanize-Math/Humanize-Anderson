import Critical.TransitEndStage
import Critical.TransitBalanceVisit
import Critical.MaskOptimizerWeak

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitGateReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {q : Seed.Plan β} (m : Method q.setup) {N L B c x : ℝ}
  (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))


variable {K v C D : ℝ} {J p p' k : ℕ}


/-- The non-dyadic observation has the same physical normalization as
a dyadic read. The cap in the final inverse is isotropic. -/
def terminalRead (P : ProbabilityMeasure Ω) (b : Course (Space Ω) m) : ℝ :=
  b.greenScale⁻¹^2*((∫ z, (⟪zeroMode,b.plainVector z⟫_ℂ).re ∂supply P)-b.greenScale)

variable {m W φ i r hn hG}

theorem EndReady.sample (h : m.EndReady W φ i r hG J p p' K C D x)
    (hc : m.EndReading W φ i r hn hG J p p' K x c) (z : Space Ω) :
    TerminalSample (physical W φ m L B N i c x hG hn r) z :=
  terminal_sample W φ m i r hn hG h.floor h.budget (Half.steps hc.origin) h.near hc.origin z

theorem entry_int {b : Course (Space Ω) m} (h : ∀ z, TerminalSample b z) :
    Integrable (fun z => (⟪zeroMode,b.plainVector z⟫_ℂ).re) (supply P) := by
  choose t ht using fun z => (h z).inverse
  have hm : Measurable (fun z => (t z).R) :=
    (b.pre b.r.k).inverse_measurable (Screen.corr Screen.iso b.finalTime) (fun z => (t z).eqn)
  simp_rw [ht]
  exact Schedule.entry_integrable _ hm (fun z => (t z).inverse_bound (show 0 < 5*q.setup.δ by
    have := q.setup.pos; positivity))

theorem terminal_pair {s δ a : ℝ} {Y Z : Hamiltonian}
    (p : Stage Screen.iso Y s δ) (d : Stage Screen.iso Z s δ)
    {w : UnitTorusL2} (hw : w = p.R zeroMode)
    {v : UnitTorusL2} (hv : v = d.R zeroMode) (K : ℕ → UnitTorusOperator) (n : ℕ)
    (shift : ∀ u : UnitTorusDomain, (Z u - Y u) - (a:ℂ) • (u:UnitTorusL2) =
      ∑ l ∈ Finset.range n, K l (u:UnitTorusL2)) :
    (⟪zeroMode,w⟫_ℂ).re - (⟪zeroMode,v⟫_ℂ).re - a*(⟪w,v⟫_ℂ).re =
      ∑ l ∈ Finset.range n, (⟪w,K l v⟫_ℂ).re := by
  let u : UnitTorusDomain := ⟨v,by rw [hv]; exact d.eqn.inDomain _⟩
  let y : UnitTorusDomain := ⟨w,by rw [hw]; exact p.eqn.inDomain _⟩
  have hy : Local.op Screen.iso Y s y = zeroMode := by
    change Local.op Screen.iso Y s ⟨w,_⟩ = _
    subst w
    exact p.eqn.apply_inverse _
  have hu : Local.op Screen.iso Z s u = zeroMode := by
    change Local.op Screen.iso Z s ⟨v,_⟩ = _
    subst v
    exact d.eqn.apply_inverse _
  have hs : ⟪w,Local.op Screen.iso Y s u⟫_ℂ = ⟪zeroMode,v⟫_ℂ := by
    have he := Local.op_symm Screen.iso s p.symm y u
    rw [hy] at he
    exact he.symm
  have he : (Local.op Screen.iso Z s u - Local.op Screen.iso Y s u) - (a:ℂ) • v =
        ∑ l ∈ Finset.range n, K l v := by
    rw [Local.op_apply,Local.op_apply,add_sub_add_right_eq_sub]
    exact shift u
  have hw' : (⟪w,zeroMode⟫_ℂ).re = (⟪zeroMode,w⟫_ℂ).re := by
    rw [← inner_conj_symm]
    rfl
  rw [← Complex.re_sum,← inner_sum,← he,hu,inner_sub_right,inner_sub_right,hs,
    inner_smul_right,Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul,hw']

end Critical.Shield.Method

