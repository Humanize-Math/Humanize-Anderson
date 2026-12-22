import Critical.JointSeveral

/-! Recover the original mass and principal part from physical
origins. The pre-insertion potential at index zero determines the
mass, since its dependence on that scalar is exactly additive. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ ξ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem recover_origin (h : (physical W φ m L B N i c ξ hG hn b).Origin W φ L B) :
    Principal (matrixKinetic G hG) ∧ |c-1| ≤ L/i.ε^2 := by
  obtain ⟨N',i',c',x',G',hG',hn',r,_,_,hp,hm,_,he⟩ := h
  have hi : i = i' := congrArg Course.i he
  subst i'
  have hd : matrixKinetic G hG = matrixKinetic G' hG' :=
    congrArg (fun z => (z.pre 0).ref) he
  refine ⟨hd.symm ▸ hp,?_⟩
  obtain ⟨z⟩ : Nonempty (Space Ω) :=
    ((Filter.Eventually.of_forall (f := ae (supply P)) (fun _ => trivial)).exists).elim
      (fun z _ => ⟨z⟩)
  have he' : (original W φ i B c (matrixKinetic G hG)).V z =
      (original W φ i B c' (matrixKinetic G hG)).V z := congrArg (fun p => (p.pre 0).V z) he
  have hb := original_shift W φ i B (matrixKinetic G hG) c' c z
  rw [he',sub_self] at hb
  have hm' : c = c' := by
    have hu := congrArg (fun A : Operator => A zeroMode) hb.symm
    change ((c-c':ℝ):ℂ) • zeroMode = 0 at hu
    have hne : zeroMode ≠ 0 := norm_ne_zero_iff.mp (by rw [zeroMode_unit]; exact one_ne_zero)
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hu).resolve_right hne))
  exact hm'.symm ▸ hm

theorem stability_origin (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      (physical W φ m L B N i c x hG hn r).Origin W φ L B →
      m.wellPlaced i r hn hG c R := by
  obtain ⟨b,K,hb',hs⟩ := prof
  obtain ⟨α,D,hα,_,hc⟩ := Decay.matrix_cost
  obtain ⟨U,hU,hu⟩ := m.physical_stability K hα hb' D
  obtain ⟨T,ht⟩ := q.setup.good
  have hπ : ∀ᶠ w : ℝ in 𝓝[>] 0, 2*Real.pi*w ≤ 1 := by
    have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1/(2*Real.pi) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [hh] with w hw
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hw).le
  refine ⟨U,hU,?_⟩
  filter_upwards [eventually_ge_atTop T,fits q.setup m.width.B,meshes hs q.setup,meshes hπ q.setup]
    with N hN hfit hv hw i c x G hG hn r hp
  have hi : N ≤ i.length := hp.start.low
  obtain ⟨hd,hm⟩ := m.recover_origin W φ i r hn hG hp
  exact hu i r (matrixKinetic G hG) hG hn (hfit i hi) (ht N hN i hi) hl hb hm rfl hd
    (by
      intro k hk f hf
      obtain ⟨H',hH',hh⟩ := hf.matrix (G := G) (hG := hG)
      rw [hh]
      intro ψ κ hψ hκ
      exact hc hH' (Real.sqrt_pos.mpr (r.pos _))
        (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ hk⟩) (hw r k hk) hψ hκ) (hv r)

end Critical.Shield.Method

