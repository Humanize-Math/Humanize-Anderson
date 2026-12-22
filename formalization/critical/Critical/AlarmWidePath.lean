import Critical.AlarmUniformData
import Critical.AlarmGain
import Critical.AlarmDiagonalTail
import Critical.AlarmMassLimit

/-! Prefix induction through the activation estimates. For the later
cut the remaining probabilistic datum is the evolution of the scalar
mode, before applying the deterministic profile compactness theorem. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {M J : ℝ}


structure WideBranch (b : ℕ → Visit (law P : Measure (Space Ω)) scope) (M J : ℝ)
    (step : ∀ n, (b n).Retained) extends Faults b M where
  α : ℕ → ℝ
  pos : ∀ n, 0 < α n
  limit : ∃ t > 0, Tendsto α atTop (𝓝 t)
  data : MassData step
  f : ℕ → Endpoint
  g : ℕ → Endpoint
  limits : Limits b (fun j => Endpoint.target (f j) (g j))
    (fun n z j => (step n).centered
      ((b n).vector (mul_pos (pos n) (b n).positive) ((f j).window (b n).radius_pos n))
      ((b n).vector (mul_pos (pos n) (b n).positive) ((g j).window (b n).radius_pos n)) z) bad J

theorem WideBranch.projection {step : ∀ n, (b n).Retained}
    (d : WideBranch b M J step) (hr : ∀ n, (b n).p.Origin W φ L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hM : 0 < M) :
    Nonempty (WideCut b M J) := by
  obtain ⟨α,hα,hα'⟩ := d.limit
  have he : ∀ᶠ n in atTop, d.α n ∈ Set.Icc (α/2) (2*α) :=
    hα'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C,hC,h⟩ := physical_patches_interval W φ m L B hα
  let ht n := mul_pos (d.pos n) (b n).positive
  have hd : DiagonalTail (α/2) (2*α) := diagonal_tail (half_pos hα) (2*α)
  obtain ⟨H,hH,hD⟩ := Visit.Retained.uniform step hr hp hl d.pos hα hα' hd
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
    H := H
    Hpos := hH
    mass := Visit.Retained.mass step hr hl hm hM d.data
    weighted := hD
    φ := φ
    C := C
    Cpos := hC
    patches := hc.mono fun n hn => (step n).patches hn
    f := d.f
    g := d.g
    limits := d.limits }⟩

structure WideHistory (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
      Nonempty (WideBranch v M J step)


theorem WideHistory.prefix (a : WideHistory W φ m L B scope J) :
    Prefix (law P : Measure (Space Ω)) scope J := by
  intro v hl
  have hb (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (a.origin _ (v n).allowed).regular.margin _ (v n).inside
  obtain ⟨M,hM,ρ,hρ,hm⟩ := isCompact_Icc.tendsto_subseq hb
  have hp : 0 < M := lt_of_lt_of_le (div_pos q.setup.beta (by norm_num)) hM.1
  by_cases hx : ∃ᶠ n in atTop, (v (ρ n)).site.microscopic
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop hx
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    obtain ⟨⟨G,hg,hx⟩,⟨b⟩⟩ := a.initial u M hu hz hp hh
    have hv := limit_strength (v := observations u) hu (fun n => (u n).inside)
      (fun n => ((u n).p.r.pos 0).trans_eq (u n).p.r.start) (.of_forall hh) hz hp G hg hx
    let d := rawHeatProjections φ (Seed.copy W 0) (fun n => (u n).p.i) hu hz hp hv
      b.f b.g (fun n => (u n).radius_pos) (Visit.period hu b.high) b.bad b.negligible
    exact ⟨ρ ∘ t,M,d,hρ.comp ht,Limits.compact (v := u) d b.limits⟩
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    have hr (n) := a.origin _ (u n).allowed
    let step n := Classical.choice (Visit.after_start (v := u n) (hr n).regular (hh n))
    obtain ⟨e⟩ := a.later u M hu hz hp hh step
    obtain ⟨c⟩ := e.projection hr a.moving hu hz hp
    let b := c.blocks hu
    let d := screenedProjections (μ := fun _ => (law P : Measure (Space Ω))) hu hz hp b.f
      (fun n z j => (b.step n).centered (b.left n j) (b.right n j) z)
      b.sums b.bad b.negligible
    exact ⟨ρ ∘ t,M,d,hρ.comp ht,Limits.compact (v := u) d b.limits⟩


theorem WideHistory.trials (d : WideHistory W φ m L B scope J)
    (hH : 100 < m.H) (hJ : 6*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, scope (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG := by
  obtain ⟨T,hT⟩ := d.prefix.trials (W := W) (φ := φ) hH hJ
  exact ⟨T,hT L B⟩

end Critical.Shield.Alarm

