import Critical.AlarmMoveKernel
import Critical.AlarmHistory
import Critical.MaskProbeScores

/-! Selection on the actual physical mesh using the integer input tape.
Both the local approximations and their probability laws are constructed
before asking for the flowing covariance and the deterministic limits. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {M J : ℝ}

theorem standard_probes {d : ℕ} [NeZero d] (u : Fin d → Pulse)
    (hu : m.probes = Pulse.probes u) : MovingProbes m := by
  intro w _
  rw [hu]
  exact Pulse.probes_translate u w

theorem Visit.after_start {v : Visit (law P : Measure (Space Ω)) scope}
    (h : Regular v.p) (hu : ¬v.site.microscopic) : Nonempty v.Retained := by
  apply v.retain h
  have ht := (v.p.r.pos 0).trans_eq v.p.r.start
  have he : Real.sqrt v.p.τ < v.p.i.length^(-20:ℝ)*v.radius := lt_of_not_ge hu
  exact (Real.sq_sqrt ht.le).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) he.le 2)

def weighted_integral {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (V : Z → UnitTorusOperator) {t : ℝ} (ht : 0 < t) (ρ : ℝ) :=
  ∫ z : Fin 3 → UnitTorus, uvScaledExteriorWeight ρ 8 z *
    ‖physicalRelativeCumulant μ ht (fun _ : Fin 2 => V) coarseCovarianceOrder z‖

structure Branch (b : ℕ → Visit (law P : Measure (Space Ω)) scope) (M J : ℝ)
    (step : ∀ n, (b n).Retained) extends Faults b M where
  α : ℕ → ℝ
  pos : ∀ n, 0 < α n
  limit : ∃ t > 0, Tendsto α atTop (𝓝 t)
  mass : Tendsto (fun n => length b n *
    ProbabilityTheory.variance (Kernel.constant (step n).effective) (law P : Measure (Space Ω)))
      atTop (𝓝 (variance M))
  weighted : ∃ (d : ℕ) (H : ℝ), 0 ≤ H ∧ ∀ᶠ n in atTop,
    weighted_integral (law P : Measure (Space Ω)) (step n).effective
      (mul_pos (pos n) (b n).positive) (length b n^(-20:ℝ)*(b n).radius) ≤
        H*(1+Real.log (length b n))^d*length b n^(-1:ℝ)
  f : ℕ → Endpoint
  g : ℕ → Endpoint
  limits : Limits b (fun j => Endpoint.target (f j) (g j))
    (fun n z j => (step n).centered
      ((b n).vector (mul_pos (pos n) (b n).positive) ((f j).window (b n).radius_pos n))
      ((b n).vector (mul_pos (pos n) (b n).positive) ((g j).window (b n).radius_pos n)) z) bad J

theorem Branch.projection {step : ∀ n, (b n).Retained}
    (d : Branch b M J step) (hr : ∀ n, (b n).p.Origin W φ L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop) :
    Nonempty (ProjectionCut b M J) := by
  obtain ⟨α,hα,hα'⟩ := d.limit
  have he : ∀ᶠ n in atTop, d.α n ∈ Set.Icc (α/2) (2*α) :=
    hα'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C,hC,h⟩ := physical_patches_interval W φ m L B hα
  let ht n := mul_pos (d.pos n) (b n).positive
  obtain ⟨a,H,hH,hD⟩ := d.weighted
  have hU (n : ℕ) := (hr n).bounded _ ((step n).prior.trans (b n).inside.le)
  have hc : ∀ᶠ n in atTop, (b n).p.Covered P (d.pos n) C := by
    filter_upwards [hl.eventually h,he] with n hn hen
    suffices ∀ p : Course (Space Ω) m, p.Origin W φ L B → length b n = p.i.length →
        p.Covered P (d.pos n) C from this _ (hr n) rfl
    rintro p ⟨N,i,c,x,G,hG,hs,r,fit,start,hd,hm,_,rfl⟩ hi
    exact hn (x := x) hG hs r fit start hd hm hi (d.pos n) hen
  have hz : ∀ᵐ z ∂(law P : Measure (Space Ω)), True := .of_forall fun _ => trivial
  obtain ⟨z,_⟩ := hz.exists
  refine ⟨{
    toFaults := d.toFaults
    step := step
    U n := q.setup.potential/micro L B (b n).p.i
    pos n := (norm_nonneg _).trans (hU n z)
    uniform := hU
    high n := (hr n).high
    t n := d.α n*(b n).cut
    ht := ht
    kernel n := Classical.choice ((step n).physical_kernel (hr n) hp (ht n))
    P := a
    H := H
    Hpos := hH
    mass := d.mass
    weighted := hD
    φ := φ
    C := C
    Cpos := hC
    patches := hc.mono fun n hn => (step n).patches hn
    f := d.f
    g := d.g
    limits := d.limits }⟩

structure PhysicalHistory (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  moving : MovingProbes m
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).site.microscopic) →
    (∃ G : ℕ → KineticMatrix, Tendsto G atTop (𝓝 1) ∧
      ∀ n, (v n).p.x = (v n).p.i.y*Real.sqrt (G n).det/length v n-1) ∧
    Nonempty (Original W φ v M J)
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      Nonempty (Branch v M J step)

theorem PhysicalHistory.history (d : PhysicalHistory W φ m L B scope J) :
    History W φ scope J where
  regular _ h := (d.origin _ h).regular
  initial := d.initial
  later v M hl hm hp h := by
    have hr (n) := d.origin _ (v n).allowed
    let step n := Classical.choice (Visit.after_start (v := v n) (hr n).regular (h n))
    obtain ⟨e⟩ := d.later v M hl hm hp h step
    exact e.projection hr d.moving hl

theorem PhysicalHistory.trials (d : PhysicalHistory W φ m L B scope J)
    (hH : 100 < m.H) (hJ : 6*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, scope (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG := by
  obtain ⟨T,hT⟩ := d.history.prefix.trials (W := W) (φ := φ) hH hJ
  exact ⟨T,hT L B⟩

end Critical.Shield.Alarm

