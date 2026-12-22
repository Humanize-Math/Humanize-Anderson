import Critical.PathHistory

/-! Uniform conversion of the single-trajectory estimates to the
marked derivative, all the way up to the physical terminal point. -/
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

def LineHistory {N : ℝ} (p : Record.Point N q.L) (j l : ℕ) (x ρ a : ℝ) (J : ℕ) : Prop :=
  ∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B p.i)))
    (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
    q.MassHistory φ W d B s m mesh p l hr hn x ρ (scale j) a J

def SlopeReduction (j : ℕ) (C D ρ a : ℝ) (J : ℕ) : Prop :=
  ∀ l, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (p : Record.Point N q.L),
    scale l ≤ N → N ≤ 2*scale l → matrixCube p.G ((10*s.δ)/256) →
    matrixCube p.G (D/scale j) → |p.i.y*Real.sqrt p.G.det/N-1| ≤ 2*d.s.β/1000 →
    ∀ {x : ℝ}, |x| ≤ q.L*Real.exp (2*N) →
    q.LineHistory φ W d B s m mesh p j l x ρ a J →
    MassSlope (q.physicalMean φ W d B s m mesh l p.i p.G)
      (d.s.β*scale l) N (C/7*scale j^(-ρ)) x p.c

theorem slope_reduction (hB : 0 < B) (profiles : m.Profiles) (norms : Collar.normalized m)
    {C D ρ a : ℝ} {J : ℕ} (hC : 7 ≤ C) (hD : 0 < D) (hρ : ρ < 1)
    (ha : Ladder.price (2*J) ≤ a) :
    ∀ᶠ j in atTop, q.SlopeReduction φ W d B s m mesh j C D ρ a J := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D₀,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  have ha₀ : 0 ≤ a := le_trans (by unfold Ladder.price; positivity) ha
  let M := 1 + Real.log (8*(q.L+1+B+1))/2
  have hβ := s.beta
  filter_upwards [q.history_reduction φ W d B s m mesh hB profiles norms hC hD hρ ha,
    scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D₀),
    scale_tendsto.eventually (eventually_ge_atTop (8*(q.L+1+B+1)+2)),
    scale_tendsto.eventually (eventually_ge_atTop (20*M/d.s.β)),
    scale_tendsto.eventually (eventually_ge_atTop (4/d.s.β)),
    scale_tendsto.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (mask_payment (2*s.setup.loss.K) s.setup.M a ρ
      (by positivity : 0 < d.s.β/4))] with j h₀ h₁ h₂ h₃ h₄ h₅ h₆ hj
  intro l hjl hl N p hlo hhi hn he hy x hx hm
  have hu : scale l ≤ p.i.length := hlo.trans p.size.length.ge
  have hv : p.i.length ≤ 2*scale l := p.size.length.le.trans hhi
  have good := ht (scale l) (h₁.trans (scale_mono hjl)) p.i hu
  have fit := hd (scale l) (h₂.trans (scale_mono hjl)) p.i hu
  have hp : Seed.Principal p.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hn a b).trans (by linarith only [s.small])
  have hr := Seed.mesh s.setup (add_nonneg q.hL zero_le_one) hB
    (h₃.trans (scale_mono hjl)) hu hv
  have htime : M ≤ d.s.β*scale l/20 := by
    linarith only [(div_le_iff₀ hβ).mp (h₄.trans (scale_mono hjl))]
  refine q.marked_slope φ W d B s m mesh p l hr good.2.1.1 hB fit hp good hn norms ?_
  intro h
  have hh := h₀ l hjl hl p hlo hhi hn he hx hr good.2.1.1 h (hm hr good.2.1.1)
  have hh' := q.moments_of_rows φ W d B s m mesh p l hr good.2.1.1 h hx hB hv
    htime hy ha₀ h₆ (scale_mono hjl) (by linarith only [(div_le_iff₀ hβ).mp h₅])
    fit hp good norms hh
  refine q.mark_of_moments φ W d B s m mesh p l hr good.2.1.1 h hx (scale_pos j) ?_ hh'
  have hw : 1 ≤ (N/(d.s.β*scale l))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (mul_pos s.beta (scale_pos l)),one_mul]
    exact (mul_le_of_le_one_left (scale_pos l).le s.short).trans hlo
  have hpos := scale_pos j
  have hM := s.setup.nonneg
  have hK : 0 ≤ s.setup.loss.K :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (mesh l p.i hr).count) (scale_pos l)
  have hg : s.setup.loss.K*scale l ≤ 2*s.setup.loss.K*scale j := by
    have hu := mul_le_mul_of_nonneg_left (scale_mono hl) hK
    rw [scale_succ] at hu
    exact hu.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans (hj.trans ?_)
  have hs := Real.rpow_nonneg hpos.le (-ρ)
  have ht := one_le_mul_of_one_le_of_one_le (by linarith only [hC] : 1 ≤ C/7) hw
  linarith only [hs,mul_le_mul_of_nonneg_right ht hs]

end Critical.Trajectory.Chart
