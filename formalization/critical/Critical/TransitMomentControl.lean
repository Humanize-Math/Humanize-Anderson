import Critical.TransitMomentStubs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentControlInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
open Trajectory (direction LocalRay Rules stateBox)

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {f n : ℕ} {R M c δ α C : ℝ} {v : State} {r : Rules} {b : ℕ → ℕ}

structure StubControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ)
    (f : ℕ) (b : ℕ → ℕ) : Prop where
  positive : 0 < N
  base : Covered W φ m B J R N
  primary : ∀ M ≥ N, ReadControl W φ m B J R M f (b 0)
  first : ∀ M ≥ N, ReadControl W φ m.half B J R M f (b 1)
  second : ∀ M ≥ N, ReadControl W φ m.half.half B J R M f (b 2)
  near₁ : ∀ M ≥ N, SightData W φ m.half B J R M
  near₂ : ∀ M ≥ N, SightData W φ m.half.half B J R M
  track : ∀ {n : ℕ} {A c : ℝ} {w : Input} {g : Gauge W φ m B A} {a : State},
    ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
    (∀ᶠ u in 𝓝 w, g.Room u) → c ≤ 1/100 → g.CenterVelocity w a N c →
    ∀ᶠ u in 𝓝[stateBox n] w, a ∈ Allowed W φ m B J R N c n u

theorem stub_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hB : 0 < B) (hb : β ≤ 1/100000000) (hj : 0 < J)
    (hclip : Clipping W φ (crudePrice m+2) (B/2))
    (hcov₁ : ∀ᶠ M in atTop, Covered W φ m.half B J R M)
    (hcov₂ : ∀ᶠ M in atTop, Covered W φ m.half.half B J R M)
    (h₀ : ∀ᶠ M in atTop, ReadControl W φ m B J R M f (b 0))
    (h₁ : ∀ᶠ M in atTop, ReadControl W φ m.half B J R M f (b 1))
    (h₂ : ∀ᶠ M in atTop, ReadControl W φ m.half.half B J R M f (b 2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N → Core W φ m B J R N →
      StubControl W φ m B J R N f b := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    (h₀.and (h₁.and (h₂.and ((sight_data W φ m.half hj hcov₁).and
      (sight_data W φ m.half.half hj hcov₂)))))
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop T,
    allowed_near W φ m J R hB hb hclip] with N hN hT ha hcov hcore
  exact ⟨hN,hcov,fun M hM => (ht M (hT.trans hM)).1,
    fun M hM => (ht M (hT.trans hM)).2.1,fun M hM => (ht M (hT.trans hM)).2.2.1,
    fun M hM => (ht M (hT.trans hM)).2.2.2.1,fun M hM => (ht M (hT.trans hM)).2.2.2.2,
    ha hcov hcore⟩

theorem Stubs.good (e : s.Stubs w v N J R n f b)
    (h : StubControl W φ m B J R N f b) (hs : ActiveCenter W φ m B J R N n w)
    (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hv : ‖direction v‖ ≤ Real.exp (8*A)) (hk : ‖kinetic v‖ ≤ A^2)
    (hK : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (hr : c ≤ β/240)
    (hz : ∀ᶠ u in 𝓝[stateBox n] w, EndDirections W φ m B J R N C α n u v) :
    let r := wideInstrument W φ m B J R hK hd hc C α
    ∀ᶠ u in 𝓝[stateBox n] w, v ∈ ((observe W φ m B J R r).tests N n).good u := by
  intro r
  have hN := h.positive
  have hA := (le_max_left N (n:ℝ)).trans_eq ha.symm
  have h₀ := h.primary A hA
  have h₁ := h.first A hA
  have h₂ := h.second A hA
  have hr₀ : r.c ≤ β/60 := by change c ≤ _;linarith only [hr,q.beta]
  have hr₁ : r.c ≤ (β/2)/60 := by change c ≤ _;linarith only [hr,q.beta]
  have hr₂ : r.c ≤ (β/2/2)/60 := by change c ≤ _;linarith only [hr]
  have hc' : c ≤ 1/100 := by linarith only [h₀.beta,hr]
  obtain ⟨hm,ht,hm₁,hm₂⟩ := e
  have hv₀ := h₀.early_center hv hk hN (show c ≤ β/60 from hr₀) h.base hs hn ha hw ht
  have ht₀ := h.track hs hn ha hw hc' hv₀
  have hV := h₀.early_views hv hk hN hN hA hr₀ h.base hn ha (fun _ => ⟨s,hw,hm⟩)
  have hV₁ := h₁.early_views hv hk hN hN hA hr₁ (h.near₁ N le_rfl).covered hn ha (by
    intro hs'
    obtain ⟨g⟩ := (h.near₁ N le_rfl).covered.grids A hA
    have hu := (h.near₁ N le_rfl).rooms hs'
    rw [← ha] at hu
    exact ⟨g,hu g,(hm₁ (by rw [ha];exact hs'.wide) g (hu g)).shorter hA⟩)
  have hW₁ := h₁.wide hv hk hN hr₁ (h.near₁ A hA) hn ha hm₁
  have hW₂ := h₂.wide hv hk hN hr₂ (h.near₂ A hA) hn ha hm₂
  filter_upwards [ht₀,hV,hV₁,hW₁,hW₂,hz] with u hu hv₀ hv₁ hw₁ hw₂ hz
  exact views_good.mpr ⟨views_good.mpr ⟨end_good.mpr ⟨wide_good.mpr
    ⟨wide_good.mpr ⟨sensor_good.mpr hu,hw₂⟩,hw₁⟩,hz⟩,hv₁⟩,hv₀⟩

end Gauge
end Critical.Shield.Method.Vary
