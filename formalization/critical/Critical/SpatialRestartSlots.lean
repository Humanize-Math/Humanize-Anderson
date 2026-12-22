import Critical.SpatialRestartCode

noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartSlotsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω Γ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [mΓ : MeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {ρ a b r e : ℝ} {Y : Γ → (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {W}

/-- A continuum of probes with finitely many possible centers. Individual
probes use their own window even when their eventual sum is global. -/
structure Slotted (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ρ a b r : ℝ) (Y : Γ → (ℕ → Ω) → ℝ) where
  n : ℕ
  center : Fin n → UnitTorus
  key : Γ → Fin n
  key_meas : Measurable key
  joint : Measurable (Function.uncurry Y)
  low : ∀ t, Bound ν₀ 128 (Y t) a
  high : ∀ t, Bound ν₀ 256 (Y t) b
  coupled : ∀ t, Bound (twins W (Metric.closedBall (center (key t)) ρ)) 128
    (fun z => Y t z.1 - Y t z.2) r

private theorem recover_bound {U : Set UnitTorus} {G : Tape → ℝ}
    {X : (ℕ → Ω) → ℝ} {p : ℕ} (hp : p ≠ 0) (h : Bound ν₀ p X a)
    (hg : Measurable G)
    (he : G ∘ project W =ᵐ[ν₀] (ν₀)[X | (rawInfo W U).space]) :
    Bound (tapeLaw W) p G a := by
  apply code_bound hg
  refine (Twin.saved h hp (rawInfo W U).le).major
    (hg.comp (project_meas W)).aestronglyMeasurable ?_
  exact he.mono (fun _ hz => (congrArg norm hz).le)

theorem Slotted.saved (h : Slotted W ρ a b r Y) :
    ∃ G : Γ → Tape → ℝ, Measurable (Function.uncurry G) ∧
      (∀ t, Localized (Metric.closedBall (h.center (h.key t)) ρ) (G t)) ∧
      (∀ t, Bound (tapeLaw W) 128 (G t) a) ∧
      (∀ t, Bound (tapeLaw W) 256 (G t) b) ∧
      (∀ t, Bound ν₀ 128 (fun z => Y t z - G t (project W z)) r) := by
  choose C hm hl he using fun i => conditional_family W (Metric.closedBall (h.center i) ρ)
    h.joint (fun t => (h.low t).integral (by decide))
  let G t := C (h.key t) t
  have hg : Measurable (Function.uncurry G) := by
    have hh : Measurable (fun z : (Γ × Tape) × Fin h.n => C z.2 z.1.1 z.1.2) :=
      measurable_from_prod_countable (fun i => hm i)
    exact hh.comp (measurable_id.prodMk (h.key_meas.comp measurable_fst))
  have hG (t : Γ) : Measurable (G t) := hg.comp measurable_prodMk_left
  refine ⟨G,hg,fun t => hl (h.key t) t,?_,?_,?_⟩
  · intro t
    exact recover_bound (U:=Metric.closedBall (h.center (h.key t)) ρ)
      (by decide) (h.low t) (hG t) (he _ t)
  · intro t
    exact recover_bound (U:=Metric.closedBall (h.center (h.key t)) ρ)
      (by decide) (h.high t) (hG t) (he _ t)
  intro t
  let m := rawInfo W (Metric.closedBall (h.center (h.key t)) ρ)
  have hc := Twin.residual (hm:=m.le) (h.coupled t) (by decide) ((h.low t).integral (by decide))
  refine hc.major ((h.low t).measured.sub ((hG t).comp
    (project_meas W)).aestronglyMeasurable) ?_
  filter_upwards [he (h.key t) t] with z hz
  change G t (project W z) = _ at hz
  rw [hz]

end Critical.Tangent.Even.Pieces
