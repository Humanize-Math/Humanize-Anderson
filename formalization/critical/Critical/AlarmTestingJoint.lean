import Critical.AlarmTestingClock

/-! The two countable lists are priced separately, and then used
jointly on the selected sample. The deterministic quantities supplied
to the selection theorem are independent of that sample. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {M J : ℝ} {X : ℕ → Space Ω → ℕ → ℝ}

namespace Schedule
variable (b : Schedule v)

theorem purchased (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (hg : Matrices v)
    (hc : Changes v M b.a b.pos X) (hm : Marks v M J) :
    ∃ d : Faults v M, ByMasks hr b.target X d.bad J := by
  obtain ⟨cf,hcf⟩ := hc.faults
  obtain ⟨mf,hmf⟩ := hm.faults
  obtain ⟨d,hd⟩ := cf.two mf
  have he (ρ ω h) (h₀ : Along b.target X d.bad ρ ω h) (hf : Focus hr ρ ω)
      (x : Series (v ∘ ρ) ω) :
      (∀ j f, x.Moved j f h) ∧ Nonempty (x.Marked J) := by
    obtain ⟨hs,ht⟩ := hd ρ ω h₀.avoid
    have hu := b.timing.steps.comp h₀.mono.tendsto_atTop
    have hp : Tendsto (fun n => (windows (v ∘ ρ) ω n).L) atTop atTop := by
      simpa only [one_div] using Visit.period (b := v ∘ ρ)
        (hl.comp h₀.mono.tendsto_atTop) (fun n => (hr (ρ n)).high)
    exact ⟨Series.weighted_moved (fun n => hr (ρ n)) hu (hg.sub h₀.mono)
      (hf.sparse hl h₀.mono) b.pos b.small (hcf ρ ω h₀.mono hs x) (b.matching h₀ x),
      Series.mark_countable (fun n => hr (ρ n)) hu hp hm.pos hm.nonnegative hm.upper
        hm.probes (hmf ρ ω h₀.mono ht x)⟩
  refine ⟨d,⟨?_,?_⟩⟩
  · intro ρ ω h h₀ hf x _ g _ _
    exact (he ρ ω h h₀ hf x).1 0 g
  · intro ρ ω h h₀ hf x _ e _
    obtain ⟨h₁,h₂⟩ := he ρ ω h h₀ hf x
    exact ⟨h₁ 0 _,fun _ => ⟨⟨id,strictMono_id,h₂⟩,
      (Eventually.of_forall fun j => h₁ (j+1) _).frequently⟩⟩

def signs (step : ∀ n, (v n).Retained) (d : Faults v M) : Signs v M step where
  toFaults := d
  α _ := b.α
  pos _ := b.pos
  limit := ⟨_,b.pos,tendsto_const_nhds⟩
  f := b.left
  g := b.right

def cutReading (step : ∀ n, (v n).Retained) :=
  (b.signs step (Faults.empty v 0)).siteX

theorem signs_paid (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (hg : Matrices v)
    (step : ∀ n, (v n).Retained)
    (hc : Changes v M b.a b.pos (b.cutReading step)) (hm : Marks v M J) :
    ∃ e : Signs v M step, ByMasks hr e.f₀ e.siteX e.bad J := by
  obtain ⟨d,hd⟩ := b.purchased hr hl hg hc hm
  exact ⟨b.signs step d,hd⟩

end Schedule
end Critical.Shield.Alarm

