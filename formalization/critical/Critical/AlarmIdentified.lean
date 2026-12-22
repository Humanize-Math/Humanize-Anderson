import Critical.AlarmPulseSelect

/-! The remaining identification problem is posed on weak limits
of actual real-chart response operators. No compactness statement,
moving-vector pairing or geometric localization assumption is used
as an input here. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {ρ : ℕ → ℕ} {ω : ℕ → Space Ω} {h : EuclideanRealL2}
  {f : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ} {bad : ℕ → ℕ → Set (Space Ω)}
  {M J : ℝ} {hr : ∀ n, (v n).p.Origin W φ L B}

theorem Family.moving (u : Family m) : MovingProbes m := by
  letI := u.pos
  rcases u.probes with h|h
  · exact standard_probes u.u h
  intro w _
  rw [h]
  exact fun j => ((orbitBank u.u).list j).translate w

theorem Family.profiles (u : Family m) : m.Profiles := by
  letI := u.pos
  rcases u.probes with h|h
  · exact m.orbit_profiles u.u h
  · exact m.bank_profiles (orbitBank u.u) h

omit [MeasurableSpace Ω] in
theorem sub_along (a : Along f X bad ρ ω h) {t : ℕ → ℕ} (ht : StrictMono t) :
    Along f X bad (ρ ∘ t) (ω ∘ t) h :=
  ⟨a.mono.comp ht,a.size,fun i => (a.limit i).comp ht.tendsto_atTop,
    fun i => ht.tendsto_atTop.eventually (a.avoid i)⟩

theorem Focus.sub (a : Focus hr ρ ω) {t : ℕ → ℕ} (ht : StrictMono t) :
    Focus hr (ρ ∘ t) (ω ∘ t) := by
  obtain ⟨K,hK,h⟩ := a.bounded
  exact ⟨ht.tendsto_atTop.eventually a.clean,K,hK,fun d => ht.tendsto_atTop.eventually (h d)⟩

structure Identified (hr : ∀ n, (v n).p.Origin W φ L B) (f : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along f X bad ρ ω h → Focus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : HighIndex (v ∘ ρ) ω) (g : EuclideanRealL2), ‖g‖ = 1 →
    Tendsto (fun n => (windows (v ∘ ρ) ω n).view (p n).test) atTop (𝓝 g) →
    Nonempty (Solution h (x.R 0 g) g zero_lt_one)
  tests : ∀ ρ ω h, Along f X bad ρ ω h → Focus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : LowIndex (v ∘ ρ) ω) (e : EuclideanRealL2),
      Rays p e → x.Known h e J

theorem Identified.compact (d : Identified hr f X bad J) (u : Family m) (hm : Matrices v)
    (hl : Tendsto (length v) atTop atTop) : CompactTests hr f X bad J := by
  constructor
  · intro ρ ω h ha hs p
    have hh : Tendsto (length (v ∘ ρ)) atTop atTop := hl.comp ha.mono.tendsto_atTop
    obtain ⟨t,g,ht,hg,he,hc,⟨x⟩⟩ :=
      joint_high (z := ω) (fun n => hr (ρ n)) hh u p
    obtain ⟨hi⟩ := d.probes _ _ _ (sub_along ha ht) (hs.sub ht) x (fun n => p (t n)) g hg hc
    exact ⟨t,ht,x.probe (p := fun n => p (t n)) he hc hg.le hi⟩
  · intro ρ ω h ha hs p hp
    have hh : Tendsto (length (v ∘ ρ)) atTop atTop := hl.comp ha.mono.tendsto_atTop
    obtain ⟨t,e,ht,he,⟨x⟩⟩ :=
      joint_low (z := ω) (fun n => hr (ρ n)) hh (hm.sub ha.mono) p hp
    have hi := d.tests _ _ _ (sub_along ha ht) (hs.sub ht) x (fun n => p (t n)) e he
    exact ⟨t,ht,x.repair he (fun n => hr (ρ (t n))) hi⟩

theorem Identified.equations {b : Faults v M} (d : Identified hr f X b.bad J)
    (u : Family m) (hg : Matrices v) (hl : Tendsto (length v) atTop atTop)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hs : ∀ n, (v n).Trusted) :
    ∃ c : Faults v M, Equations v f X c.bad J :=
  (d.compact u hg hl).equations u.profiles hl hm hs

end Critical.Shield.Alarm

