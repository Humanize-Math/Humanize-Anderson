import Critical.PathPackedWindow
import Critical.JointExclusions

/-! Local inputs on a mass interval imply the packed comparison.
The exponent in the terminal fourth power can always be increased
once the number of comparable active scales has been fixed. -/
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

variable (scope : Alarm.Course (Space Ω) m → Prop)

def BallMass (x ρ S a : ℝ) (κ₀ γ : ℝ) (f : ℕ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let y := p.i.y*Real.sqrt p.G.det/N-1
  let hg := matrixCube_of_upper p.symm p.cube
  let A := q.lineOperator φ W d B s m mesh p j hr hn

  (∀ c ∈ uIoo x p.c, RunsIn W φ scope (q.L+1) B (scale j) p.i c y hg ∧
    (supply P).real {z | (K^2*S^a)^2/2 < fourth (resolved (A c z) zeroMode)} ≤
      Real.exp (-80*scale j) ∧ m.LocalInputs W φ p.i (mesh j p.i hr) hn hg c κ₀ γ f) ∧
  ∀ᵐ c : ℝ, c ∈ uIoo x p.c →
    |q.anchor φ W d B s m mesh p j hr hn c - w| ≤ S^(-ρ)/16

variable (align : ℕ → Record.Box → Record.Box → ℝ)

def BallCross (p z : ℕ → Record.Box) (k l : ℕ) (ρ A N σ a : ℝ) (κ₀ γ : ℝ) (f : ℕ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ)),
    q.BallMass φ W d B s m mesh r l hr hn scope x ρ N a κ₀ γ f) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

def BallEstimate (κ₀ γ : ℝ) (J f : ℕ) (N : ℝ) : Prop :=
  ∀ (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Seed.Mesh s.setup N (Seed.micro (q.L+1) B i)),
    RunsIn W φ scope (q.L+1) B N i c x hG →
    m.LocalInputs W φ i r hn hG c κ₀ γ f → m.fewBad W φ i r hn hG c J f

theorem ball_estimate (hB : 0 < B) (prof : m.Profiles)
    (origin : ∀ v, scope v → v.Origin W φ (q.L+1) B)
    (trust : ∃ T : ℝ, ∀ v, scope v → T ≤ v.i.length →
      ∀ j < v.r.k, v.trusted (supply P) j) {κ₀ γ : ℝ} (hκ : 0 < κ₀) (hγ : 0 < γ) :
    ∃ J : ℕ, ∀ f : ℕ, ∀ᶠ N in atTop, q.BallEstimate φ W d B s m scope κ₀ γ J f N := by
  obtain ⟨T,ht⟩ := trust
  obtain ⟨J,_,hJ⟩ := m.exclusions W φ prof (add_nonneg q.hL zero_le_one) hB hκ hγ
  refine ⟨J,fun f => ?_⟩
  filter_upwards [hJ f,eventually_ge_atTop T] with N hN hT
  intro i c x G hG hn r ha
  have hp := origin _ (ha hn r)
  exact hN hG hn r hp (ht _ (ha hn r) (hT.trans hp.start.low))

theorem ball_mass {x ρ S a κ₀ γ : ℝ} {J f : ℕ}
    (hu : q.BallEstimate φ W d B s m scope κ₀ γ J f (scale j))
    (hs : 1 ≤ S)
    (h : q.BallMass φ W d B s m mesh p j hr hn scope x ρ S a κ₀ γ f) :
    q.PackedMass φ W d B s m mesh p j hr hn scope x ρ S (max a (Ladder.price (2*J))) J f := by
  refine ⟨?_,h.2⟩
  intro c hc
  obtain ⟨hx,hy,hz⟩ := h.1 c hc
  refine ⟨hx,(measureReal_mono ?_).trans hy,hu _ _ _ _ _ _ hx hz⟩
  intro z hv
  have he := Real.rpow_le_rpow_of_exponent_le hs (le_max_left a (Ladder.price (2*J)))
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (by have := zero_lt_one.trans_le hs; positivity)
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) 2) (by norm_num)) hv

theorem ball_cross (p z : ℕ → Record.Box) (k l : ℕ) {ρ A S σ a κ₀ γ : ℝ} {J f : ℕ}
    (hu : q.BallEstimate φ W d B s m scope κ₀ γ J f (scale l))
    (hs : 1 ≤ S)
    (h : q.BallCross φ W d B s m mesh scope align p z k l ρ A S σ a κ₀ γ f) :
    q.PackedCross φ W d B s m mesh scope align p z k l ρ A S σ
      (max a (Ladder.price (2*J))) J f :=
  ⟨fun hr hn => q.ball_mass φ W d B s m mesh _ _ hr hn scope hu hs (h.1 hr hn),h.2⟩

end Critical.Trajectory.Chart
