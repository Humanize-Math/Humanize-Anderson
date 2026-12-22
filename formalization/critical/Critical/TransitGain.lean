import Critical.TransitRows

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitGainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)

theorem cluster_slope (hB : 0 < B) (norms : Collar.normalized m) (ρ : ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ j in atTop, ∀ l : ℕ, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (r : Record.Point N q.L),
      scale l ≤ N → N ≤ 2*scale l → matrixCube r.G ((10*s.δ)/256) →
      |r.i.y*Real.sqrt r.G.det/N-1| ≤ 2*d.s.β/1000 →
      ∀ {x ε : ℝ}, |x| ≤ q.L*Real.exp (2*N) →
      0 ≤ ε → matrixCube r.G ε → 512*ε/(5*s.δ)^3 ≤ (scale j)^(-ρ)/16 →
      (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
        (hn : 0 < (⌊r.i.length⌋₊:ℝ)),
        q.MassCluster φ W d B s m mesh r l hr hn x ρ (scale j) a) →
      MassSlope (q.physicalMean φ W d B s m mesh l r.i r.G) (d.s.β*scale l) N
        ((1:ℝ)/4*(scale j)^(-ρ)) x r.c := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  let M := 1 + Real.log (8*(q.L+1+B+1))/2
  have hβ := s.beta
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop (20*M/d.s.β)),
    scale_tendsto.eventually (eventually_ge_atTop (4/d.s.β)),
    scale_tendsto.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (eventually_ge_atTop (8*(q.L+1+B+1)+2)),
    q.marked_rows φ W d B s m mesh hB norms,
    scale_tendsto.eventually
      (mask_payment (2*s.setup.loss.K) s.setup.M a ρ (by positivity : 0 < d.s.β/4))]
    with j h₁ h₂ h₃ h₄ h₅ h₆ hrow hj
  intro l hl hk N r hlow hhi hnear hy x ε hx hε he he' hcl
  have hlo : scale l ≤ r.i.length := hlow.trans r.size.length.ge
  have hhi' : r.i.length ≤ 2*scale l := r.size.length.le.trans hhi
  have good := ht (scale l) (h₁.trans (scale_mono hl)) r.i hlo
  have fit := hd (scale l) (h₂.trans (scale_mono hl)) r.i hlo
  have hp : Seed.Principal r.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hnear a b).trans (by linarith only [s.small])
  have hu : M ≤ d.s.β*scale l/20 := by
    linarith only [(div_le_iff₀ hβ).mp (h₃.trans (scale_mono hl))]
  have hr := Seed.mesh s.setup (add_nonneg q.hL zero_le_one) hB
    (h₆.trans (scale_mono hl)) hlo hhi'
  have hn := good.2.1.1
  apply q.marked_slope φ W d B s m mesh r l hr hn hB fit hp good hnear norms
  intro h
  have hrows := hrow l hl hk r hlow hhi hnear ha hx hε he he' hr hn h (hcl hr hn)
  have hm := q.moments_of_rows φ W d B s m mesh r l hr hn h hx hB hhi' hu hy ha h₅
    (scale_mono hl) (by linarith only [(div_le_iff₀ hβ).mp h₄]) fit hp good norms hrows
  apply q.mark_of_moments φ W d B s m mesh r l hr hn h hx (scale_pos j) _ hm
  have hw : 1 ≤ (N/(d.s.β*scale l))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (mul_pos s.beta (scale_pos l)),one_mul]
    exact (mul_le_of_le_one_left (scale_pos l).le s.short).trans hlow
  have hs := scale_pos j
  have hM := s.setup.nonneg
  have hK : 0 ≤ s.setup.loss.K :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (mesh l r.i hr).count)
      (scale_pos l)
  have he : s.setup.loss.K*scale l ≤ 2*s.setup.loss.K*scale j := by
    have ht := mul_le_mul_of_nonneg_left (scale_mono hk) hK
    rw [scale_succ] at ht
    exact ht.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans (hj.trans ?_)
  have hw' := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hs.le (-ρ))
  linarith only [hw']

end Critical.Trajectory.Chart
