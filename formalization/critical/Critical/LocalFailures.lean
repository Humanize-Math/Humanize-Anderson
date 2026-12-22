import Critical.LocalRead
import Critical.LocalRisk
import Critical.MaskAuxMesh

/-! Margins for both clippings on the actual input tape. The bare
threshold is halved and the auxiliary amplitude threshold is 1/32.
The cost of their union is computed in the unconditioned sample law. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

def bareLoss : Set FieldSample :=
  {u | clampedPotential (B/2) i.strength i.ε u ≠ rawPotential i.strength i.ε u}

def noiseLoss (n : ℝ) : Set (Tape j) :=
  ⋃ k : Fin (j+1), {u | 1/32 < ‖jitter r j n k u‖}

def failures (n : ℝ) : Set (Tape j) :=
  (fun u => u 0) ⁻¹' bareLoss i B ∪ noiseLoss r j n

theorem bareLoss_measurable : MeasurableSet (bareLoss i B) := by
  letI : BorelSpace FieldSample := ⟨rfl⟩
  let clip : C(ℂ, ℂ) :=
    ⟨fun z => ((max (-(B/2)/i.ε^2)
      (min ((B/2)/i.ε^2) (coupling i.strength i.ε * z.re)) : ℝ) : ℂ),
     Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
      (continuous_const.mul Complex.continuous_re)))⟩
  let bare : C(ℂ, ℂ) :=
    ⟨fun z => ((coupling i.strength i.ε * z.re : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_re)⟩
  have hc : Continuous (clampedPotential (B/2) i.strength i.ε) :=
    ContinuousMap.continuous_postcomp clip
  have hb : Continuous (rawPotential i.strength i.ε) := ContinuousMap.continuous_postcomp bare
  exact (isClosed_eq hc hb).measurableSet.compl

theorem noiseLoss_measurable (n : ℝ) : MeasurableSet (noiseLoss r j n) := by
  letI : MeasurableSpace C(UnitTorus, ℝ) := borel _
  letI : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
  exact MeasurableSet.iUnion fun k =>
    measurableSet_lt measurable_const (jitter_measurable r j n k).norm

theorem failures_measurable (n : ℝ) : MeasurableSet (failures i r B j n) :=
  ((bareLoss_measurable i B).preimage (measurable_pi_apply 0)).union
    (noiseLoss_measurable r j n)

theorem margins {u : Tape j} (h : u ∉ failures i r B j n) :
    clampedPotential (B/2) i.strength i.ε (u 0) = rawPotential i.strength i.ε (u 0) ∧
    ∀ k ≤ j, ‖jitter r j n k u‖ ≤ 1/32 :=
  ⟨Classical.byContradiction fun hc => h (Or.inl hc),fun k hk =>
    le_of_not_gt fun he => h (Or.inr (Set.mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_of_le hk⟩,he⟩))⟩

private theorem bareLoss_law :
    (supply P).real (m.data W φ i r j ⁻¹' ((fun u => u 0) ⁻¹' bareLoss i B)) =
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) := by
  have he := (m.entry_law_zero W φ i r).trans (Resampling.field_law φ W i).symm
  have hh := congrArg (fun μ : Measure FieldSample => μ.real (bareLoss i B)) he
  simp only [Measure.real,Measure.map_apply (m.entry_measurable W φ i r 0)
    (bareLoss_measurable i B),Measure.map_apply (Resampling.field_measurable φ W i)
      (bareLoss_measurable i B)] at hh
  exact hh

private theorem noiseLoss_tail {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      ∀ (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      (supply P).real (m.data W φ i r j ⁻¹' noiseLoss r j ⌊i.length⌋₊) ≤ Real.exp (-180*N) := by
  filter_upwards [aux_tail m.d.φ W s.beta (show (0:ℝ) < 1/32 by norm_num) 181,
    s.loss.ready s.beta,eventually_ge_atTop (8*(L+B+1)+2)] with N h hgood hN i hi hu r j hj
  let n : ℝ := ⌊i.length⌋₊
  let w (k : ℕ) := Real.sqrt (r.t (k+1))
  have hf : MeasurePreserving Prod.fst (supply P) (Seed.product P : Measure (ℕ → Ω)) := by
    refine ⟨measurable_fst,?_⟩
    change ((Seed.product P : Measure (ℕ → Ω)).prod (gaussianReal 0 1)).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have htail (k : Fin (j+1)) :
      (supply P).real (m.data W φ i r j ⁻¹' {u | 1/32 < ‖jitter r j n k u‖}) ≤
        Real.exp (-181*N) := by
    have hk : k.val+1 ≤ r.k := (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.isLt)).trans hj
    have hl' : Real.exp (-3*N) ≤ w k := by
      apply Real.le_sqrt_of_sq_le
      rw [sq,← Real.exp_add,show -3*N + -3*N = -6*N by ring]
      exact (micro_bottom hl hb hN hu).trans (r.first _ hk)
    have hu' : w k ≤ Real.exp (-β*N) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
      rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
      exact r.last _ hk
    let D := {x | 1/32 < ‖aux m.d.φ W k n (w k) x‖}
    letI : MeasurableSpace C(UnitTorus, ℝ) := borel _
    letI : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
    have hd : MeasurableSet D := measurableSet_lt measurable_const
      (aux_measurable m.d.φ W k n (w k)).norm
    have he : m.data W φ i r j ⁻¹' {u | 1/32 < ‖jitter r j n k u‖} = Prod.fst ⁻¹' D := by
      ext z
      simp only [Set.mem_preimage,Set.mem_setOf_eq,m.jitter_data W φ i r j
        (Nat.lt_succ_iff.mp k.isLt)]
      rfl
    rw [he,hf.measureReal_preimage hd.nullMeasurableSet]
    exact h i hi hu k (w k) hl' hu'
  have hk : ((j+1:ℕ):ℝ) ≤ Real.exp N := by
    refine (Nat.cast_le.mpr hj).trans (r.count.trans ?_)
    rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
    exact hgood.2.2.2
  rw [noiseLoss,Set.preimage_iUnion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => htail k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show N + -181*N = -180*N by ring]


local instance readSpace {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
    (p : Parametrization ρ) : MeasurableSpace p.X := p.space

def rejected {t : Fin (r.tiles j).n} {p₀ : ℝ}
    (p : Parametrization (m.pairLaw W φ i r j t n p₀)) : Set (p.X × ℝ) :=
  (fun z => (p.read z).2.1) ⁻¹' failures i r B j n

theorem rejected_measurable {t : Fin (r.tiles j).n} {p₀ : ℝ}
    (p : Parametrization (m.pairLaw W φ i r j t n p₀)) :
    MeasurableSet (m.rejected W φ i r B j p) :=
  (failures_measurable i r B j n).preimage p.measurable.snd.fst

theorem read_failures {t : Fin (r.tiles j).n} {p₀ : ℝ}
    (p : Parametrization (m.pairLaw W φ i r j t n p₀)) (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    p.ν.real (m.rejected W φ i r B j p) =
      (supply P).real (m.data W φ i r j ⁻¹' failures i r B j n) := by
  have he := congrArg (fun μ : Measure (Tape j) => μ.real (failures i r B j n))
    (m.read_input W φ i r j t p hp)
  simp only [Measure.real,Measure.map_apply p.measurable.snd.fst (failures_measurable i r B j n),
    Measure.map_apply (m.data_measurable W φ i r j) (failures_measurable i r B j n)] at he
  exact he

private theorem combine {x y N : ℝ} (hN : 1 ≤ N) (hx : x ≤ Real.exp (-(y+1)*N)) :
    x + Real.exp (-(y+1)*N) ≤ Real.exp (-y*N) := by
  calc
    _ ≤ 2*Real.exp (-(y+1)*N) := by linarith only [hx]
    _ ≤ Real.exp N*Real.exp (-(y+1)*N) := mul_le_mul_of_nonneg_right
      (by linarith only [hN,Real.add_one_le_exp N]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,show N + -(y+1)*N = -y*N by ring]

theorem failure_budget {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤ Real.exp (-180*N) →
      ∀ (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ {p₀ : ℝ}, p₀ ∈ Set.Icc (0:ℝ) 1 → ∀ {t : Fin (r.tiles j).n}
        (p : Parametrization (m.pairLaw W φ i r j t ⌊i.length⌋₊ p₀)),
        p.ν.real (m.rejected W φ i r B j p) ≤ Real.exp (-179*N) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),m.noiseLoss_tail W φ hl hb]
    with N hN h i hi hu hc r j hj p₀ hp t p
  rw [m.read_failures W φ i r B j p hp,failures,Set.preimage_union]
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((m.bareLoss_law W φ i r B j).trans_le hc) (h i hi hu r j hj)).trans ?_)
  simpa only [show (179:ℝ)+1 = 180 by norm_num] using
    (combine (x := Real.exp (-((179:ℝ)+1)*N)) (y := 179) hN le_rfl)

/-- Only the anchor at the original value of the Gaussian coordinate
needs a margin. The reference tape in its charge is held fixed. -/
def Safe (t : Fin (r.tiles j).n) (E : Set UnitTorus) (A δ : ℝ) {p₀ : ℝ}
    (p : Parametrization (m.pairLaw W φ i r j t n p₀)) : Prop :=
  p.h ≤ 1 ∧ 100*N ≤ p.L ∧ p.ν.real p.bad ≤ Real.exp (-101*N) ∧
  ∀ᵐ z ∂p.ν, z ∉ p.bad →
    clampedPotential (B/2) i.strength i.ε ((p.read z).2.1 0) =
      rawPotential i.strength i.ε ((p.read z).2.1 0) →
    (∀ k ≤ j, ‖jitter r j n k (p.read z).2.1‖ ≤ 1/32) →
    Nonempty (Anchor (fun v => m.jumpCost i r B c d a hn j t (p.read (z.1,v))) z.2 p.h
      (m.spectralCost i r B c d a hn j t E A δ (p.read z)))

def MarginSites (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ) : Prop :=
  ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∀ t : Fin (r.tiles j).n,
    ∃ p : Parametrization (m.pairLaw W φ i r j t n p₀),
      m.Safe W φ i r B c d a hn j t (E t) A δ p

theorem margin_good {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤ Real.exp (-180*N) →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
        (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ),
      m.MarginSites W φ i r B c d a hn j E A δ →
      m.GoodSites W φ i r B c d a hn j E A δ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),m.failure_budget W φ hl hb]
    with N hN h i hi hu hc hn r j hj c d a E A δ h₀ p₀ hp t
  obtain ⟨p,hh,hL,hb',hs⟩ := h₀ p₀ hp t
  let e := m.rejected W φ i r B j p
  have hem : MeasurableSet e := m.rejected_measurable W φ i r B j p
  let q := {p with bad := p.bad ∪ e, exception := p.exception.union hem}
  refine ⟨q,⟨hh,hL,?_⟩,?_⟩
  · haveI := p.probability
    have he : p.ν.real e ≤ Real.exp (-101*N) :=
      (h i hi hu hc r j hj hp p).trans (Real.exp_le_exp.mpr (by linarith only [hN]))
    refine (measureReal_union_le p.bad e).trans ((add_le_add hb' he).trans ?_)
    simpa only [show (100:ℝ)+1 = 101 by norm_num] using
      (combine (x := Real.exp (-((100:ℝ)+1)*N)) (y := 100) hN le_rfl)
  · refine hs.mono fun z hz hz' => ?_
    obtain ⟨h₁,h₂⟩ := margins i r B j (n := (⌊i.length⌋₊:ℝ)) (u := (p.read z).2.1)
      (fun he => hz' (Or.inr he))
    exact hz (fun h => hz' (Or.inl h)) h₁ h₂

theorem margin_local {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤ Real.exp (-180*N) →
      s.potential/micro L B i ≤ Real.exp (6*N) →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (c : ℝ) (d : Kinetic) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ {R A : ℝ}, 0 < R → 0 ≤ A →
      m.MarginSites W φ i r B c d (matrixHeat G hG) hn j ((r.tiles j).region R) A s.δ →
      Seed.Local (supply P) (m.live W φ i r B c d (matrixHeat G hG) hn j)
        (m.cellsAt W φ i r B c d (matrixHeat G hG) hn j) ((r.tiles j).region R) A s.δ
        ((r.t (j+1))^2*Real.exp (-N)) := by
  filter_upwards [m.margin_good W φ hl hb,m.good_local W φ hl hb]
    with N hs h i hi hu hc hv hn r j hj c d G hG hm hg hp R A hr ha h₀
  exact h i hi hu hv hn r j hj c d hG hm hg hp hr ha
    (hs i hi hu hc hn r j hj c d _ _ A s.δ h₀)

/-- The same choice of threshold works for the physical and recorded
couplings, including every lower cutoff in the common corridor. -/
theorem half_threshold :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ N₀ : ℝ, ∀ B ≥ B₀, ∀ N ≥ N₀, ∀ i : Cutoff,
      N ≤ i.length → i.strength ≤ 2*Real.pi →
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤ Real.exp (-180*N) := by
  obtain ⟨B,hB,T,hT⟩ := Seed.threshold φ W
  exact ⟨2*B, by positivity, T, fun _ h => hT _ (by linarith only [h])⟩

end Method
end Critical.Shield
