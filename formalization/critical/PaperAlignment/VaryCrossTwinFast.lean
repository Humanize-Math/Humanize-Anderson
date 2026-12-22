import PaperAlignment.VaryCrossTwinInitial

/-! Propagation on all full dyadic intervals, simultaneously for every
pair of successful starting masses in a common controlled walk. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body
open Trajectory (Rules Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge
namespace Batch
open MatrixStart
variable {B J : ℝ} {v : Chart} {d : LocalPlan (v.rate/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R T D κ γ : ℝ} {k j : ℕ} {r : Rules} {p : Walk W m B f b k}
  {F : ℝ → State → Fast} {x y : ℝ} {V K δ : ℝ}

theorem twin_recorded (h : p.Control J A H r) (hj : k ≤ j) (hl : j+1 < f.i.last)
    (hx : (p.plan A).Safe x) (hnar : Narrow d.s.β H (scale j) r)
    (ht : Span W φ m B J b.B r (scale j) F (allowance κ (scale j))) :
    RecordedChange W φ m B J b.B F j (p.routeStamp v d x) (allowance κ (scale j)) := by
  obtain ⟨hu,hv,hd⟩ := h.route_span hj hl hx hnar ht
  have hm := state_inverse _ (h.route_land hj (Nat.lt_of_succ_lt hl) hx).2.toInside
    (p.routeStamp_point (v:=v) (d:=d) x j)
  have hm' := state_inverse _ (h.route_land (Nat.le_succ_of_le hj) hl hx).2.toInside
    (p.routeStamp_point (v:=v) (d:=d) x (j+1))
  rw [← hm] at hu hd
  rw [← hm'] at hv hd
  have he : 0 ≤ allowance κ (scale j) := by unfold allowance; positivity
  exact ⟨hu,hv,hd.trans (by linarith only [he])⟩

theorem TwinSection.top (ht : TwinSection W φ m B J b.B r κ)
    (hk : 0 < κ) (H : ℝ) :
    ∀ᶠ j in atTop, ∀ {f : VaryEndpoint.Frame} {k : ℕ} {A : ℝ}
      {p : Walk W m B f b k} (h : p.Control J A H r) {x y : ℝ},
      (p.plan A).Safe x → (p.plan A).Safe y → j ≤ f.i.last →
      FastClose κ f.i.last (h.topStamp v d x) (h.topStamp v d y) := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (ht.initial (v:=v) (d:=d) hk H)
  filter_upwards [eventually_ge_atTop j₀] with j hj
  intro f k A p h x y hx hy hl
  exact (h₀ f.i.last (hj.trans hl) h hx hy).1 rfl

theorem TwinSection.fast (ht : TwinSection W φ m B J b.B r κ)
    (hk : 0 < κ) (H : ℝ) :
    ∀ᶠ j in atTop, ∀ {f : VaryEndpoint.Frame} {k : ℕ} {A : ℝ}
      {p : Walk W m B f b k} (_ : p.Control J A H r) {x y : ℝ},
      (p.plan A).Safe x → (p.plan A).Safe y → k ≤ j → j < f.i.last →
      FastClose κ j (p.routeStamp v d x j) (p.routeStamp v d y j) := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (ht.initial (v:=v) (d:=d) hk H)
  obtain ⟨K,δ,hK,hδ,hi⟩ := ht
  have hD : 0 < 8*r.accumulated := by linarith only [r.positive]
  obtain ⟨j₁,h₁⟩ := eventually_atTop.mp (hi _ hD)
  obtain ⟨j₂,h₂⟩ := eventually_atTop.mp (twin_narrow r s H)
  obtain ⟨j₃,h₃⟩ := eventually_atTop.mp
    (scale_tendsto.eventually (eventually_ge_atTop (1:ℝ)))
  filter_upwards [eventually_ge_atTop j₀,eventually_ge_atTop j₁,eventually_ge_atTop j₂,
    eventually_ge_atTop j₃,Comparison.backward hK hδ hk] with j hj₀ hj₁ hj₂ hj₃ hback
  intro f k A p h x y hx hy hkj hj
  let w := p.routeStamp v d x
  let z := p.routeStamp v d y
  have hle : j ≤ f.i.last-1 := by omega
  refine hback j (f.i.last-1) le_rfl hle
    (fun n => firstChange n (w n) (z n)) (fun n => secondChange (w n) (z n)) ?_ ?_
  · exact (h₀ _ (hj₀.trans hle) h hx hy).2 (hkj.trans hle) (by omega)
  intro n hn hn'
  have hl : n+1 < f.i.last := by omega
  have hkn := hkj.trans hn
  have hnar : Narrow d.s.β H _ r := (h₂ _ (hj₂.trans hn)).1
  have hnar' : Narrow d.s.β H _ r := (h₂ _ (hj₂.trans (Nat.le_succ_of_le hn))).1
  obtain ⟨F,hF,_⟩ := h₁ _ (hj₁.trans hn)
  exact hF.compare (h₃ n (hj₃.trans hn)) hK (show κ ≤ 24*κ by linarith only [hk])
    (twin_recorded (v:=v) (d:=d) h hkn hl hx hnar hF.travel)
    (twin_recorded (v:=v) (d:=d) h hkn hl hy hnar hF.travel)
    (h.route_ends hkn (Nat.lt_of_succ_lt hl) hx hy hnar)
    (h.route_ends (Nat.le_succ_of_le hkn) hl hx hy hnar')

end Batch
end Critical.Shield.Method.Vary
