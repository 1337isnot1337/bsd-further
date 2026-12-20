/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.LowerShort
public import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.BSD.RADCOM.C02.ApproximationProof
import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Casting
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Encode
import OAI.NumberTheory.BSD.RADCOM.C02.Book.EnterStage
import OAI.NumberTheory.BSD.RADCOM.C02.Book.LimitBook
import OAI.NumberTheory.BSD.RADCOM.C02.Book.TransportBook
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Arithmetic
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Double
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drift
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Economics
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Produce
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Secant
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Sound
import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Tour
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.CopyGroup
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.March
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Price
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Trees
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Value
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendPay
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.CellProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Horizon
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Residue
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Wing
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Attach
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Grow
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Garden
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Harvest
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Bound
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Optimal
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Cold
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.LandingProof
import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Focus
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Decode
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Ink
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Stable
import OAI.NumberTheory.BSD.RADCOM.C02.Keep
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Launch
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Sources
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cellar
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.MomentProof
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Realize
import OAI.NumberTheory.BSD.RADCOM.C02.PP.Finish
import OAI.NumberTheory.BSD.RADCOM.C02.Panorama
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Apartment
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Foundry
import OAI.NumberTheory.BSD.RADCOM.C02.Print.PaintDistance
import OAI.NumberTheory.BSD.RADCOM.C02.Produce
import OAI.NumberTheory.BSD.RADCOM.C02.ProveEnhanced
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Stage
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.DensityProof
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.MaterialProof
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Play
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.RecordsProof
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.PanelProof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.VictoryProof
import OAI.NumberTheory.BSD.RADCOM.C02.SepNeutral
import OAI.NumberTheory.BSD.RADCOM.C02.SepUP
import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Calibrate
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Fan.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear.Book
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Slice.Stage
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Transfer
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Assembly
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact.Representation
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Preserve
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetProviders
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowProviders
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Make.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Conditioning
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Existence
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Peeling
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.UltraTrial
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Assembly
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Reduction
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.SpecProof
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.ChartTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Exists
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Move
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.ArrowProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Assembly
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.CutProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.DiagProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FormComplete
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FractionProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceProof
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CalibrateProof
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheoryProof
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagRules
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FreshProof
import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Grid
import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Proof
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin
import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Accounts
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ArcProof
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Bridge
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Forcing
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.PanelProof
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Subdivide
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Thin
import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Specialization
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Service
import OAI.NumberTheory.BSD.RADCOM.C04.FA.AssemblyProof
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideHarvest
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvidePacer
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideRipen
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.Provide
import OAI.NumberTheory.BSD.RADCOM.C04.First.CanvasProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.DigitProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.DrawingProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.EngineProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.KoszulProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.LowerProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.ProjectionProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.SlotProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImageProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.CoreProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HWallsProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetFinish
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetPeak
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.KitProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ShortenProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.CostsProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LocalProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.CompanyProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.ConstructionProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.PairProof
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LimitCoords
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveProof
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.TransferProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PricingProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.ShorteningProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TransportProof
import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Provider
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Provide
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Proof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.AdvanceProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.BinProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.CatalogProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.FoundProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.LaunchProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.NavigateProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.OrdersProof
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Provider
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Split
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.DetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.FreezeProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.TheoryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Workshop
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Asymptotic
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Binary
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Condition
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Shear
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Spectral
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LedgerProof
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Optimize
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Rotation
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.InputProof
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iterate
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PrepareProof
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.TransportProof
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Service
import OAI.NumberTheory.BSD.RADCOM.C05.EI.AdvancedProof
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimitProvider
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Extraction
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Gap
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Sharp
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Zoom
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Theorem
import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Construction
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Detection
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Extraction
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Proof
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Conclusion
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Limit
import OAI.NumberTheory.BSD.RADCOM.C05.Law.Assemble
import OAI.NumberTheory.BSD.RADCOM.C05.Law.ToolsProof
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.ClearanceProof
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Complete
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Send
import OAI.NumberTheory.BSD.RADCOM.C05.Post.AppendingProof
import OAI.NumberTheory.BSD.RADCOM.C05.Post.VariationProof
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Develop
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Dial
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Exposure
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Production
import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Proof
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Input
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Retain
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Trident
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.First
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Second
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Fresh
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Initial
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Joint
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.ClosureProof
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Synthesis
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Coherence
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.LastProof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.PlayProof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Close
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Compact
import OAI.NumberTheory.BSD.RADCOM.C06.Split.GameFinish
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Keep
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Assembly
import OAI.NumberTheory.BSD.RADCOM.C06.Split.SightFinish
import OAI.NumberTheory.BSD.RADCOM.C06.Split.ViewFinish
import OAI.NumberTheory.BSD.RADCOM.C06.StageProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CashCompact
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CastingProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Director
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Exit
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.FoundationProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine.Via
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PromotionProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PropagationProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SightProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SupplyProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UnfreezeProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UsePress
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Assemble
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Finish
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Main
import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Provide
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Finish
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Mean.Theorem
import OAI.NumberTheory.BSD.RADCOM.C07.B.Joint.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.MaskTheory
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.Scale
import OAI.NumberTheory.BSD.RADCOM.C07.B.Move.Calibrate
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Vertical
import OAI.NumberTheory.BSD.RADCOM.C07.B.Retrofit.Engine
import OAI.NumberTheory.BSD.RADCOM.C07.B.Switch.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Reduction
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Assembly
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Carry
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Display
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.FrameProof
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Motion
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Price
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rates
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Signal
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Assembly
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Motor
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Price
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Vertical
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.BridgeProof
import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Build
import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Main
import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Service
import OAI.NumberTheory.BSD.RADCOM.C07.C.Triple.Wall
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.D.Cal
import OAI.NumberTheory.BSD.RADCOM.C07.D.LocalProof
import OAI.NumberTheory.BSD.RADCOM.C07.D.Loop
import OAI.NumberTheory.BSD.RADCOM.C07.D.Move
import OAI.NumberTheory.BSD.RADCOM.C07.D.RawProof
import OAI.NumberTheory.BSD.RADCOM.C07.D.Read
import OAI.NumberTheory.BSD.RADCOM.C07.D.Realize
import OAI.NumberTheory.BSD.RADCOM.C07.D.Schedule
import OAI.NumberTheory.BSD.RADCOM.C07.D.StageProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal.Calibration
import OAI.NumberTheory.BSD.RADCOM.C07.E.CollisionLoss
import OAI.NumberTheory.BSD.RADCOM.C07.E.InputProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KDProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.PushProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Separation
import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Comm
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Polarize
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionRules
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Atlas
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Audit
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Fuse
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Gain
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernels
import OAI.NumberTheory.BSD.RADCOM.C08.Core.PadsProof
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Passage
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Algebra
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Phase
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Price
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Section
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Star
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Assembly
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.LiftProof
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Mixed
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Seat
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Padding
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Prepare
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Service
import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.GearProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Match
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableProof
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Fun
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C08.Split.AmplifyBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Combine
import OAI.NumberTheory.BSD.RADCOM.C08.Split.CorrectBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.ExecuteBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.FittingBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.InstallBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.LiftBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.ReadBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.ReduceBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SpineBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.UpgradeBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueBuild
import OAI.NumberTheory.BSD.RADCOM.C09.Base.Shade
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Finish
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeBox
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Numeric
import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Supply
import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Proof
import OAI.NumberTheory.BSD.RADCOM.C09.Stage
import OAI.NumberTheory.BSD.RADCOM.C09.Star.PanProof
import OAI.NumberTheory.BSD.RADCOM.C09.Star.SHService
import OAI.NumberTheory.BSD.RADCOM.C09.Star.WeaverService
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LawProof
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.MiddleProof
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomService
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Bank.Portfolio
import OAI.NumberTheory.BSD.RADCOM.C10.Calib.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Close.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Total
import OAI.NumberTheory.BSD.RADCOM.C10.First.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.First.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Tower
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Harness
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Limit
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Platen
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Diamond
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.IntervalTheorems
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Provider
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Assemble
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Moment
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Recovery
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Freeze
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Recovery
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Return
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.FinalLens
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Finish
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Projection
import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Endpoint
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Decouple
import OAI.NumberTheory.BSD.RADCOM.C10.Wiring
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Root
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Sequence
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Seal
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Step
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Sell
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Calls
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Grade
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Limit
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Sheet
import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Proof
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Assign.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Hull
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Service
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Bridge
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Land
import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Cyl
import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Proof
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.APIPf
import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Thin
import OAI.NumberTheory.BSD.RADCOM.C11.Guarding.Proof
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Service
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.BinaryProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Match.Selection
import OAI.NumberTheory.BSD.RADCOM.C11.Match.TraceStep
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Analysis.Diagonal
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber.Moment
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Closure
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Evaluator.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.MomentPf
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.PassagePf
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.ProbePf
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Limit
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Split
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provide
import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShiftProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.EnergyProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.SandwichProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ScoreProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.ClampProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.BasicProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.IntervalProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.PencilProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Post.Lift
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Post.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.PrefixProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Product.Theorem
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Theorem
import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Resolve
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Deterministic
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral.Plane
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral.Transparency
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.PureProof
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SingleProof
import OAI.NumberTheory.BSD.RADCOM.C11.Spine
import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenProof
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Amplification
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Audit
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Balance
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Calibration
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Knot
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Variational
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.InstallProof
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.RichProof
import OAI.NumberTheory.BSD.RADCOM.C11.XY.ReadProof
import OAI.NumberTheory.BSD.RADCOM.C12.Axes.Synthesis
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Accounts
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.BakeProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.ConditionProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Complete
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.PadProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Recover
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.RefineProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigid
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Run
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Specialization
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Polar
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.FlatProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.OuterProof
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Proof
import OAI.NumberTheory.BSD.RADCOM.C12.Install
import OAI.NumberTheory.BSD.RADCOM.C12.StageProof
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Service
import OAI.NumberTheory.BSD.RADCOM.C13.Assembly
import OAI.NumberTheory.BSD.RADCOM.C13.AxisSetup
import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Proof
import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Form
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelValues
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Transfer
import OAI.NumberTheory.BSD.RADCOM.C13.Center.Service
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Energy
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Joint
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Quadratic
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Rule
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Single
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Tensor
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck.Relay
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sow
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sprout
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Tiles
import OAI.NumberTheory.BSD.RADCOM.C13.Match.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Boxing
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Geometry
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Numeric
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Receiving
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Shipping
import OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Conclusion
import OAI.NumberTheory.BSD.RADCOM.C14.Back.LocalKit
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Output
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Stabilize
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Seeds.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.HorizontalProof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Impact
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Echo
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.InterferenceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ReadoutProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ResonanceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.PrimitiveProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.ReceptionProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.SurvivalProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Wave
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Dictionary
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Paired
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.OneTag
import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Service
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Redeem
import OAI.NumberTheory.BSD.RADCOM.C14.Lifting
import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Rigidity
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Thicken
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Collision
import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Assembly
import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Provider
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Placement
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Ridge
import OAI.NumberTheory.BSD.RADCOM.C15.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Axis
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Combine
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Descent
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Splitting
import OAI.NumberTheory.BSD.RADCOM.C15.Force
import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Found
import OAI.NumberTheory.BSD.RADCOM.C15.StageProof
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Proof
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.UpToService
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Kit
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Mirror
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskeringService
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeProvider
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Existence
import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleProvider
import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeProvider
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Diagram
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Gauge
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathProvider
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.FrameProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RankProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowsProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.SplitProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.StackProof
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cube
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.PositiveProof
import OAI.NumberTheory.BSD.RADCOM.EC.H.Proof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Detect
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.DivLES
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.DivisionProof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Endpoint
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Horizontal
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Literal
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Model
import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandStack
import OAI.NumberTheory.BSD.RADCOM.EC.Local.RowProof
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandBasis
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandProof
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.PeakProof
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Inputs
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Provider
import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Provision
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Finish
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Bridge
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofRR
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofShifts
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.BaseChange
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Conclusion
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Inputs
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Generic
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Lift
import OAI.NumberTheory.BSD.RADCOM.Hub.Heavy
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Realize
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Trim
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Compact
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Saturation
import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Return
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ConstSpect
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NProof
import OAI.NumberTheory.BSD.RADCOM.Hub.Spine
import OAI.NumberTheory.BSD.RADCOM.IsoSat.Conclusion
import OAI.NumberTheory.BSD.RADCOM.LitMult.Proof
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Assembly
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Plotting
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Terms
import OAI.NumberTheory.BSD.RADCOM.MRP.Projection
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Estimate
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Laws
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.SelectionProof
import OAI.NumberTheory.BSD.RADCOM.Mix.Construction
import OAI.NumberTheory.BSD.RADCOM.Mix.DisplaceProof
import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySlope
import OAI.NumberTheory.BSD.RADCOM.Mix.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketProof
import OAI.NumberTheory.BSD.RADCOM.Mix.Restoration
import OAI.NumberTheory.BSD.RADCOM.Mix.ShearProof
import OAI.NumberTheory.BSD.RADCOM.Mix.TransferProof
import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Proof
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Laws
import OAI.NumberTheory.BSD.RADCOM.Pencil.Steps
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordFamily
import OAI.NumberTheory.BSD.RADCOM.Pressure.Tensor
import OAI.NumberTheory.BSD.RADCOM.Region.Proof
import OAI.NumberTheory.BSD.RADCOM.ST.CheapProof
import OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Provide
import OAI.NumberTheory.BSD.RADCOM.ST.Finish
import OAI.NumberTheory.BSD.RADCOM.ST.Upgrade
import OAI.NumberTheory.HeckeWeil.AR.ProductProof
import OAI.NumberTheory.HeckeWeil.AR.Recognition
import OAI.NumberTheory.HeckeWeil.AR.RescaleCost
import OAI.NumberTheory.HeckeWeil.AR.Revaluation
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof
import OAI.NumberTheory.HeckeWeil.AR.Transverse
import OAI.NumberTheory.HeckeWeil.EN.ProveIntegral
import OAI.NumberTheory.HeckeWeil.G.ResetProof
import OAI.NumberTheory.HeckeWeil.T.Proof
import OAI.NumberTheory.RankCircuits.Place.Complete
import OAI.NumberTheory.ShaFiniteness.Thermal.Packing

/-!
# Vanishing gives points on short models

The private lemmas below share recurring inputs across the stages of the proof.
Applications use explicit arguments so that assembling the final theorem needs
no search for instances.
-/

namespace OAI.NumberTheory.BSD.RADCOM

theorem Join.UnaryDivide : UnaryDivide := @unaryDivide jetDivision
theorem Join.UnaryRR : UnaryRR := @unaryRR Curve.thetaPositive
theorem Join.Unary : Unary := @unary Curve.thetaPositive cubeLaw Join.UnaryRR

theorem Join.UnaryCover : UnaryCover :=
  @unaryCover Join.UnaryDivide cubeLaw Join.Unary (@unaryFactor Join.UnaryDivide)

theorem Join.UnaryShifts : UnaryShifts := @unaryShifts Curve.thetaPositive cubeLaw AG.cohigher

theorem Join.UnaryStable : UnaryStable :=
  @unaryStable (@unaryStableInput jetDivision cubeLaw Join.Unary) Join.UnaryCover

theorem Join.Curve.RR : Curve.RR :=
  @RRAux.provide (@RRAux.cohomology AG.cohigher)
    (@RRAux.elliptic Curve.thetaPositive Join.UnaryCover
       (@unaryCoh Join.UnaryShifts Join.UnaryCover Join.UnaryStable Join.Unary cubeLaw))
    (@RRAux.widths cubeLaw) RRAux.diagonalization cubeLaw Join.UnaryRR

theorem Join.Curve.WidthRank : Curve.WidthRank :=
  @Curve.widthRank cubeLaw Join.Curve.RR AG.cohigher

theorem Join.HW.AR.RecognitionAPI.{u} : HeckeWeil.AR.RecognitionAPI.{u} :=
  HeckeWeil.AR.recognitionAPI.{u}

theorem Join.HW.AR.AngleAPI.{u, v} : HeckeWeil.AR.AngleAPI.{u, v} :=
  HeckeWeil.AR.instAngleAPI.{u, v}

theorem Join.Find.Orders : Find.Orders := @Find.Play.orders Find.Play.bins

theorem Join.Find.FoundAPI : Find.FoundAPI :=
  @Find.foundAPI (@Find.navigate Join.HW.AR.AngleAPI.{1, 0} logChebot)
    (@Find.advance Join.HW.AR.AngleAPI.{1, 0} Find.Play.bins Join.Find.Orders) Find.Play.bins
    Find.Search.required Join.Find.Orders Find.generatorCatalog
    (@Find.launch Join.HW.AR.AngleAPI.{1, 0} Find.Play.bins)

theorem Join.BandBasis : BandBasis := @Curve.BandChange.basis Curve.Lattes.api
theorem Join.BandStack : BandStack := @bandStack cubeLaw Join.Unary jetDivision Join.BandBasis

theorem Join.JetRowThm : JetRowThm :=
  @Curve.RowAux.jetRow_service cubeLaw Curve.Lattes.api Join.BandStack

theorem Join.Jet.GeometryAPI : Jet.GeometryAPI :=
  @Jet.geometryAPI HeckeWeil.AR.cutAPI.{1} Join.JetRowThm (@Curve.rowStack.{0} Join.BandStack)

theorem Join.RowContact : RowContact := @rowContact Join.BandStack jetDivision Join.JetRowThm
theorem Join.HW.Ent.IntegralAPI : HeckeWeil.Ent.IntegralAPI := HeckeWeil.Ent.ENProof.integralAPI
theorem Join.Witt.BoxAPI : Witt.BoxAPI := @Witt.boxAPI Witt.digitAPI Rostrum.prism

theorem Join.HW.AR.TransverseAPI.{u} : HeckeWeil.AR.TransverseAPI.{u} :=
  HeckeWeil.AR.transverseAPI.{u}

theorem Join.C02.LiftAPI :
    @C02.LiftAPI HeckeWeil.AR.rescaleAPI.{1} HeckeWeil.G.resetAPI Join.HW.AR.TransverseAPI.{1} :=
  @C02.Gaussian.Focus.api HeckeWeil.AR.rescaleAPI.{1} HeckeWeil.G.resetAPI
    Join.HW.AR.TransverseAPI.{1} Join.HW.AR.RecognitionAPI.{1} HeckeWeil.AR.cutAPI.{1}
    HeckeWeil.AR.scoreAPI.{1} HeckeWeil.AR.strikeAPI HeckeWeil.AR.displAPI.{1}

theorem Join.HW.T.GetsAPI : HeckeWeil.T.GetsAPI := @HeckeWeil.T.API.toGetsAPI HeckeWeil.T.api
theorem Join.HW.T.WidthAPI : HeckeWeil.T.WidthAPI := @HeckeWeil.T.API.toWidthAPI HeckeWeil.T.api
theorem Join.HW.T.ScoreAPI : HeckeWeil.T.ScoreAPI := @HeckeWeil.T.API.toScoreAPI HeckeWeil.T.api

theorem Join.HW.T.VolAPI : HeckeWeil.T.VolAPI := @HeckeWeil.T.API.toVolAPI HeckeWeil.T.api

theorem Join.Sep.VictoryAPI : Sep.VictoryAPI :=
  @Sep.victoryAPI
    (@Sep.panelAPI Join.HW.T.GetsAPI Join.HW.T.WidthAPI Join.HW.T.ScoreAPI Join.HW.T.VolAPI
       (@HeckeWeil.T.API.toStripAPI HeckeWeil.T.api)) Sep.Hall.segment_api Join.HW.T.GetsAPI
    Join.HW.T.WidthAPI Join.HW.T.ScoreAPI Join.HW.T.VolAPI

theorem Join.RankCircuits.Spectrum.WAPI : RankCircuits.Spectrum.WAPI :=
  @Rostrum.wapi Rostrum.prism

theorem Join.Dusk.CellAPI : Dusk.CellAPI := @Dusk.Inner.cells Witt.rowAPI Witt.transferAPI.{1}
theorem Join.Dusk.DigitAPI : Dusk.DigitAPI := @Dusk.digit_api Join.Dusk.CellAPI
theorem Join.Witt.JetRowAPI : Witt.JetRowAPI := @Witt.jetRowAPI Rostrum.prism
theorem Join.Dusk.PayAPI : Dusk.PayAPI := @Dusk.pay_api Join.Dusk.CellAPI Witt.rowAPI

theorem Join.Dusk.BranchAPI : Dusk.BranchAPI :=
  @Dusk.Down.branchService Join.Witt.JetRowAPI Join.Dusk.PayAPI Join.Dusk.DigitAPI

theorem Join.Rostrum.Backend : Rostrum.Backend :=
  @Rostrum.backend
    (@Rostrum.Winery.provide (@TPM.Bucketing.serviceBuckets TPM.Motion.arch_motion))
    Join.RankCircuits.Spectrum.WAPI (@Dusk.Inner.legacy Join.Dusk.CellAPI) Join.Dusk.DigitAPI
    Join.Dusk.BranchAPI (@Witt.jetForceAPI.{1} Rostrum.prism) Join.Witt.JetRowAPI

theorem Join.Dusk.ResidueAPI : Dusk.ResidueAPI :=
  @Dusk.Inner.residues Join.Dusk.CellAPI Join.Dusk.DigitAPI

theorem Join.Dusk.BoxCopyAPI : Dusk.BoxCopyAPI :=
  @Dusk.Down.boxCopyService Join.Dusk.DigitAPI Join.Dusk.BranchAPI Join.Dusk.ResidueAPI
    Join.Dusk.PayAPI Witt.rowAPI Join.Witt.JetRowAPI

theorem Join.Rostrum.MarketTheorem : Rostrum.MarketTheorem :=
  @Rostrum.marketTheorem @Join.Rostrum.Backend
    (@Rostrum.Bureau.panorama Rostrum.prism Join.RankCircuits.Spectrum.WAPI Join.Dusk.DigitAPI
       Join.Dusk.BranchAPI Join.Dusk.BoxCopyAPI Fan.density_service
       (@Rostrum.supplied Rostrum.prism Join.RankCircuits.Spectrum.WAPI))

theorem Join.CT.WardAPI : CT.WardAPI := @CT.wardAPI CT.weatherAPI CT.doubleAPI

theorem Join.Dusk.BoxPriceAPI : Dusk.BoxPriceAPI :=
  @Dusk.Down.boxPriceService Join.Dusk.DigitAPI Join.Dusk.BranchAPI Join.Dusk.BoxCopyAPI

theorem Join.CT.SlideAPI : CT.SlideAPI :=
  @CT.slide_provider Fan.density_service Join.Dusk.DigitAPI Join.Dusk.BranchAPI
    Join.Dusk.BoxCopyAPI Join.Dusk.BoxPriceAPI

theorem Join.CT.TradeAPI : CT.TradeAPI :=
  @CT.tradeProof Join.CT.WardAPI (@CT.economics Join.CT.WardAPI CT.secantAPI)
    (@CT.produce Join.Dusk.BranchAPI Join.Dusk.DigitAPI Join.CT.SlideAPI Join.CT.WardAPI)

theorem Join.CT.ArithmeticAPI : CT.ArithmeticAPI :=
  @CT.arithmeticAPI
    TPM.supply
    (@TPM.LandingProof.provide Join.HW.T.ScoreAPI) Stamp.coldTransfer Join.Rostrum.MarketTheorem
    (@CT.Deliver.delivery Join.HW.T.ScoreAPI Join.CT.TradeAPI Charge.charge
       (@Stamp.ticketRegularity Join.HW.T.ScoreAPI Join.HW.T.WidthAPI Join.HW.T.GetsAPI))
    Join.CT.TradeAPI Join.Dusk.BranchAPI Join.CT.SlideAPI

theorem Join.HW.AR.ProductDisplAPI.{u} : HeckeWeil.AR.ProductDisplAPI.{u} :=
  HeckeWeil.AR.productDisplAPI.{u}

theorem Join.Moment.Glue.API : Moment.Glue.API :=
  @Moment.Glue.api
    (@Moment.momentGoal HeckeWeil.AR.displAPI.{1} HeckeWeil.AR.revalAPI.{1}
       Join.HW.AR.ProductDisplAPI.{1}) PP.Target.realizes

theorem Join.Print.Factory : Print.Factory :=
  @Print.Table.factory Join.HW.T.ScoreAPI Join.HW.T.GetsAPI Join.HW.T.WidthAPI
    Join.Moment.Glue.API

theorem Join.Dusk.AskCopyAPI : Dusk.AskCopyAPI :=
  @Dusk.provideAskCopy Join.Dusk.DigitAPI Join.Dusk.ResidueAPI

theorem Join.Rays.Material : Rays.Material :=
  @Rays.material_service Fan.density_service (@Dusk.realize_provider Join.Dusk.CellAPI)
    Join.Dusk.DigitAPI Join.Dusk.BranchAPI Witt.rowAPI Join.Witt.BoxAPI Join.Witt.JetRowAPI
    Witt.digitAPI Join.Dusk.BoxPriceAPI Join.Dusk.AskCopyAPI
    (@Dusk.Down.askCostService Witt.rowAPI Join.Dusk.PayAPI Join.Dusk.AskCopyAPI)
    Join.Dusk.PayAPI

theorem Join.C02.Opening : C02.Opening :=
  @CT.opening Join.Sep.VictoryAPI Join.CT.ArithmeticAPI
    (@Print.printers Join.Print.Factory Join.Moment.Glue.API)
    (@Print.saneGoal Join.Print.Factory Join.Moment.Glue.API)
    (@Stamp.transfer Join.HW.T.ScoreAPI Join.HW.T.WidthAPI Join.HW.T.GetsAPI
       Stamp.Shear.estimate (@Stamp.Digit.digitMove Stamp.Shear.estimate) Stamp.Fan.bounds
       (@Stamp.sliceAPI Join.HW.T.ScoreAPI Join.HW.T.WidthAPI))
    (@Stamp.readout HeckeWeil.AR.strikeAPI HeckeWeil.AR.displAPI.{1} Join.HW.T.ScoreAPI
       Join.HW.T.WidthAPI Join.HW.T.GetsAPI)
    (@Print.paintLawsAPI Join.HW.T.GetsAPI Join.HW.T.WidthAPI)
    (@Print.paintDistAPI Join.HW.T.GetsAPI Join.HW.T.WidthAPI) HeckeWeil.AR.displAPI.{1}
    (@CT.radio HeckeWeil.AR.displAPI.{1} Join.HW.AR.ProductDisplAPI.{1} HeckeWeil.AR.strikeAPI)
    (@Rays.play (@Rays.deliverRecords Join.Rays.Material Witt.digitAPI) Join.Rays.Material
       HeckeWeil.AR.strikeAPI HeckeWeil.AR.displAPI.{1} Join.HW.AR.ProductDisplAPI.{1})
    (@Graph.Song.sampleGoal HeckeWeil.AR.displAPI.{1} HeckeWeil.AR.strikeAPI
       (@Print.apartment Join.HW.T.ScoreAPI Join.HW.T.WidthAPI HeckeWeil.AR.strikeAPI
          HeckeWeil.AR.displAPI.{1}))
    (@Enlarge.provideStart
       (@Enlarge.provideEnlargeAPI Enlarge.provideRaising Enlarge.providePlanting
          Enlarge.provideCombining Enlarge.provideAssignment Enlarge.provideTransfer))

theorem Join.Tape.Approximation :
    @Tape.Approximation Join.HW.Ent.IntegralAPI Join.HW.AR.RecognitionAPI.{1} :=
  @Tape.approximation Join.HW.Ent.IntegralAPI Join.HW.AR.RecognitionAPI.{1}
    HeckeWeil.AR.displAPI.{1} Witt.digitAPI Join.Witt.BoxAPI
    (@C02.produce HeckeWeil.AR.rescaleAPI.{1} HeckeWeil.G.resetAPI Join.HW.AR.TransverseAPI.{1}
       Graph.service_proof C02.provideWindows Join.C02.LiftAPI)
    (@C02.festival Join.C02.Opening (@C02.Sync.sync (@C02.Sync.core HeckeWeil.G.resetAPI)))

theorem Join.First.SeedThm : First.SeedThm :=
  @First.seed_thm
    (@First.slotStage Join.HW.AR.AngleAPI.{1, 0} C04.Engine.engineThm.{1, 0} logChebot)
    (@First.drawingStage Join.HW.AR.AngleAPI.{1, 0})
    (@First.canvasStage Join.HW.AR.AngleAPI.{1, 0} HeckeWeil.AR.cutAPI.{1}
       (@First.lowerStage Join.HW.AR.AngleAPI.{1, 0}))
    (@First.digitStage HeckeWeil.AR.cutAPI.{1} Join.HW.AR.AngleAPI.{1, 0})

theorem Join.C04.Company : @C04.Join.Company Join.HW.AR.RecognitionAPI.{1} :=
  @C04.Join.company Join.HW.Ent.IntegralAPI Join.HW.AR.RecognitionAPI.{1} HeckeWeil.AR.strikeAPI
    HeckeWeil.AR.scoreAPI.{1} HeckeWeil.AR.displAPI.{1} HeckeWeil.AR.cutAPI.{1}
    Join.Tape.Approximation
    (@First.Workshop.factory Join.HW.Ent.IntegralAPI Join.HW.AR.RecognitionAPI.{1}
       HeckeWeil.Ent.Both.provide Join.Witt.BoxAPI Witt.digitAPI HeckeWeil.AR.cutAPI.{1}
       Join.HW.AR.AngleAPI.{1, 0} Join.First.SeedThm)
    (@BookData.creation HeckeWeil.AR.strikeAPI HeckeWeil.AR.displAPI.{1}
       Join.HW.AR.ProductDisplAPI.{1})

theorem Join.RowLocal.{u} : RowLocal.{u} :=
  @rowLocal.{u} Join.BandStack jetDivision Join.JetRowThm

theorem Join.Jet.CostsAPI : Jet.CostsAPI :=
  @Jet.costsAPI Join.Jet.GeometryAPI Join.JetRowThm
    (@Curve.RowAux.rowSplit_service Join.JetRowThm Join.BandBasis Curve.Lattes.api Join.Unary
       cubeLaw jetDivision) Curve.packetFields (@First.koszul Join.HW.AR.AngleAPI.{1, 0})
    Join.HW.AR.AngleAPI.{1, 0} RankCircuits.placeAPI

theorem Join.C04.Raster.FirstDiagramThm : C04.Raster.FirstDiagramThm :=
  @C04.Raster.firstDiagramThm Join.Jet.GeometryAPI
    (@Jet.localAPI Join.JetRowThm Join.RowContact Join.RowLocal.{0})
    (@First.projectionAPI Join.HW.AR.AngleAPI.{1, 0}) Join.HW.AR.AngleAPI.{1, 0}
    (@Sand.sandwichThm Curve.Lattes.api Join.BandBasis Join.Curve.WidthRank cubeLaw Join.Unary
       jetDivision Join.JetRowThm) Join.Jet.CostsAPI

theorem Join.C04.PairSupply : @C04.Join.PairSupply Join.HW.AR.RecognitionAPI.{1} :=
  @C04.Join.pairSupply Join.HW.AR.RecognitionAPI.{1} HeckeWeil.AR.strikeAPI
    Join.HW.AR.AngleAPI.{1, 0} Join.Find.FoundAPI C04.Lift.provide_transfer
    (@Jet.launchAPI Join.Jet.GeometryAPI Join.HW.AR.AngleAPI.{1, 0} Curve.packetFields
       Join.JetRowThm Join.RowContact RankCircuits.placeAPI) Join.C04.Company
    Join.C04.Raster.FirstDiagramThm

theorem Join.Carpet.SimulationTheory : Carpet.SimulationTheory :=
  @Carpet.simulationTheory Builder.whiskering_available

theorem Join.Envelope.Available : Envelope.Available :=
  @Envelope.available Sheet.Abel.theory Coh.SF.strictifier Chart.freeTheory

theorem Join.Carpet.RealizationTheory : Carpet.RealizationTheory :=
  @Carpet.realizationService Join.Carpet.SimulationTheory Sheet.Abel.theory
    Sheet.freeReplacement Join.Envelope.Available

theorem Join.C03.Casting.Theory : C03.Casting.Theory :=
  @C03.Casting.theory
    (@C03.Casting.patternTheory Join.HW.AR.RecognitionAPI.{1} HeckeWeil.AR.cutAPI.{1}
       C02.Cell.exactTheory HeckeWeil.G.Stage.gridTheory C03.Casting.assembly)
    (@Carpet.Win.theory (@Carpet.Win.existence Carpet.Win.closedness) Carpet.conditioning
       Carpet.peeling) Join.Carpet.RealizationTheory Coh.prove_freshness

theorem Join.C04.Lift.ReceiveComponent : C04.Lift.ReceiveComponent :=
  @C04.Lift.receiveComponent_service Join.C03.Casting.Theory C03.Casting.specTheory
    (@Graph.castGoal C03.Casting.specTheory Graph.decode) Coh.calibrateLit
    (@BookData.casting Join.HW.AR.RecognitionAPI.{1} HeckeWeil.AR.strikeAPI)
    (@Sep.casting_proof Join.HW.AR.RecognitionAPI.{1} HeckeWeil.AR.cutAPI.{1}
       HeckeWeil.AR.scoreAPI.{1}) HeckeWeil.AR.rescaleAPI.{1}

theorem Join.Envelope.Transports : Envelope.Transports :=
  @Envelope.transports Sheet.Abel.theory Coh.SF.strictifier

theorem Join.Coh.ComparisonTheory : Coh.ComparisonTheory :=
  @Coh.Comparison.theory
    (@Coh.genericViaTheory (@Sheet.abelUpToTheory Sheet.Abel.theory)
       Join.Carpet.SimulationTheory) Join.Envelope.Transports

theorem Join.Coh.AliasTheory : Coh.AliasTheory :=
  @Coh.Alias.provideAliasTheory Join.Coh.ComparisonTheory Coh.SF.strictifier
    (@Coh.Alias.provideBase Coh.SF.strictifier Sheet.freeReplacement Coh.Alias.reflection)
    Coh.Alias.reflection Coh.Alias.spectators

theorem Join.Coh.HullTheory : Coh.HullTheory :=
  @Coh.provide_hull Join.Carpet.RealizationTheory Join.Coh.ComparisonTheory Coh.Alias.reflection

theorem Join.Coh.TrimTheory : Coh.TrimTheory :=
  @Coh.provideTrim Join.Coh.AliasTheory
    (@Coh.provide_weakTrim Join.Coh.HullTheory Join.Coh.ComparisonTheory)

theorem Join.Coh.Limit.Theory.{u} : Coh.Limit.Theory.{u} :=
  @Coh.Limit.theory.{u} @Coh.Ultra.fractionTheory.{u} @Coh.Ultra.cutTheory.{u}
    @Coh.Ultra.ArrowProofs.arrowTheory.{u} @Coh.Ultra.PlaceProofs.placeTheory.{u}
    @Coh.Ultra.formTheory.{u} Join.Envelope.Available Sheet.freeReplacement Coh.chartTheory

theorem Join.Sep.LimitKeep.{u} : Sep.LimitKeep.{u} :=
  @Sep.keepLimit.{u} Sep.transfer_proof Sep.upTransfer_proof.{u}

theorem Join.BookData.Compact.{u} : BookData.Compact.{u} :=
  @BookData.compact.{u} HeckeWeil.AR.strikeAPI

theorem Join.SlotTheory : SlotTheory := @provideSlotTheory C04.Engine.engineThm.{1, 0}

theorem Join.PhaseRF.KernelTheory : PhaseRF.KernelTheory :=
  @PhaseRF.kernelTheory Join.SlotTheory PhaseRF.localTheory

theorem Join.PhaseRF.PrSlotTheory : PhaseRF.PrSlotTheory :=
  @PhaseRF.prSlotTheory Join.PhaseRF.KernelTheory

theorem Join.ST.CheapService : @ST.CheapService Coh.Place.Evaluation.eval :=
  @ST.cheapProof Coh.Place.Evaluation.eval Join.SlotTheory Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory

theorem Join.ST.UpgradeService : @ST.UpgradeService Coh.Place.Evaluation.eval :=
  @ST.upgrade Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.PhaseRF.PrSlotTheory
    Join.ST.CheapService

theorem Join.PhaseRF.InputThm : @PhaseRF.InputThm Coh.Place.Evaluation.eval :=
  @PhaseRF.inputThm Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory PhaseRF.localTheory
    Join.SlotTheory Join.ST.UpgradeService

theorem Join.C08.CoreTheory : C08.CoreTheory :=
  @C08.CoreTasks.coreTheory Rotor.atlas_task Rotor.passage_provider Rotor.audit_task actionTask
    Rotor.FusionProof.provide Rotor.KernelProof.provide Rotor.GainProof.provide
    C08.CoreTasks.focus

theorem Join.C08.SectionTheory : C08.SectionTheory :=
  @C08.sectionTheory Join.C08.CoreTheory tensorPressureTheory

theorem Join.C08.RectangleTheory : C08.RectangleTheory :=
  @C08.rectangleTheory Join.C08.CoreTheory Join.C08.SectionTheory

theorem Join.C09.SoftHard.Service.{u} : C09.SoftHard.Service.{u} :=
  @C09.SoftHard.service.{u} tensorPressureTheory

theorem Join.C08.OptimizerTheory : C08.OptimizerTheory :=
  @C08.optimizerTheory tensorPressureTheory Join.C08.CoreTheory Join.C08.SectionTheory
    Join.C09.SoftHard.Service.{0}

theorem Join.C08.StarTheory.{u} : C08.StarTheory.{u} :=
  @C08.starTheory.{u} tensorPressureTheory algebraTheory Join.C08.CoreTheory
    Join.C08.SectionTheory Join.C08.RectangleTheory Join.C08.OptimizerTheory

theorem Join.C08.PriceTheory : C08.PriceTheory :=
  @C08.priceTheory algebraTheory Join.C08.CoreTheory Join.C08.SectionTheory
    Join.C08.StarTheory.{0}

theorem Join.C08.PhasePriceTheory : @C08.PhasePriceTheory Coh.Place.Evaluation.eval :=
  @C08.phasePriceTheory Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
    Join.PhaseRF.InputThm Join.C08.CoreTheory Join.C08.PriceTheory

theorem Join.Coh.KDTheory : Coh.KDTheory :=
  @Coh.kdTheory Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.ST.UpgradeService
    Join.C08.PhasePriceTheory

theorem Join.RestrictionTheory : RestrictionTheory :=
  @restrictionTheory rfTransport (@rTheory Join.SlotTheory provideSlotAffine) Join.Coh.KDTheory

theorem Join.SlotCompletion : SlotCompletion := @slotCompletion Join.SlotTheory

theorem Join.C04.FA.Assembly : C04.FA.Assembly :=
  @C04.FA.assembly C04.FA.Folner.providePacer C04.FA.provideRipen
    (@C04.FA.Relay.provide Sheet.upTheory
       (@C04.Lift.outer_service.{0} Coh.coordTheory Join.Coh.TrimTheory
          Join.BookData.Compact.{0} BookData.keep Join.Sep.LimitKeep.{0}
          Join.Coh.Limit.Theory.{0})) Join.RestrictionTheory
    (@C04.FA.harvest Join.SlotCompletion)

theorem Join.JetLaw : JetLaw :=
  @JetProof.provideJetLaw Join.JetRowThm Join.RowContact Join.RowLocal.{0}

theorem Join.C04.Diagonal.Criterion : C04.Diagonal.Criterion :=
  @C04.Diagonal.provideCriterion Join.JetLaw
    (@C04.Diagonal.Duo.provideDuo
       (@C04.Diagonal.Duo.provideForcing C04.Diagonal.provideAccounts C04.Diagonal.provideQuota
          C04.Diagonal.Duo.Panel.providePanelTheory))
    (@C04.Diagonal.provideThreePoint C04.Diagonal.provideQuota
       (@C04.Diagonal.Kite.provideThinGain C04.Diagonal.provideAccounts
          C04.Diagonal.provideArcTheory))

theorem Join.Coh.Limit.DiagTheory.{u} : Coh.Limit.DiagTheory.{u} :=
  @Coh.Limit.diagTheory.{u} (@Coh.Strong.buildTheory Join.Envelope.Transports)

theorem Join.Coh.ReturnTheory.{u} : Coh.ReturnTheory.{u} :=
  @Coh.provideReturnTheory.{u} Coh.provideConstSpect.{u} Coh.provideConstSpect.{0}
    Sheet.upTheory Join.Coh.Limit.Theory.{0} Join.Coh.Limit.DiagTheory.{0}

theorem Join.PacketRF.Transport : PacketRF.Transport := @PacketRF.transport Join.JetLaw

theorem Join.C04.Construction : C04.Construction :=
  @C04.construction Curve.packetFields Join.HW.AR.RecognitionAPI.{1} Join.C04.PairSupply
    (@C04.Lift.receive_service Join.C04.Lift.ReceiveComponent Coh.coordTheory
       Join.Coh.TrimTheory Sheet.upTheory Join.Coh.Limit.Theory.{0} Join.Sep.LimitKeep.{0}
       Join.BookData.Compact.{0} BookData.keep) Join.C04.FA.Assembly
    (@C04.Recovery.provide Join.SlotTheory Join.C04.Diagonal.Criterion)
    (@Coh.provideSaturation Join.Coh.ComparisonTheory Join.Coh.HullTheory Join.Coh.TrimTheory
       Join.Coh.AliasTheory
       (@Coh.Ink.provideCompactness Sheet.upTheory Join.Coh.Limit.Theory.{1})
       Positive.Theory.positiveLemma.{1}) Join.Coh.ReturnTheory.{0} Coh.coordTheory
    Join.RestrictionTheory Join.PacketRF.Transport BookData.keep (@Sep.keep Sep.transfer_proof)

theorem Join.Coh.NSatTheory : Coh.NSatTheory :=
  @Coh.nSatTheory Join.Coh.Limit.Theory.{0} Join.Coh.Limit.DiagTheory.{0}
    Join.Coh.ReturnTheory.{0}

theorem Join.LitMult.Arithmetic : LitMult.Arithmetic :=
  @LitMult.arithmetic cubeLaw Join.Curve.WidthRank

theorem Join.Curve.WidthKernel : Curve.WidthKernel :=
  @Curve.Kernel.widthKernel Join.Curve.RR cubeLaw AG.Kernel.divLES

theorem Join.WallFreezeTheory : WallFreezeTheory := @wall_freeze_theory wall_ray_theory

theorem Join.WallDetTheory : WallDetTheory :=
  @wall_det_theory Join.WallFreezeTheory HMat.regionTheory

theorem Join.WallTheory : WallTheory := @wall_theory Join.WallDetTheory HMat.regionTheory
theorem Join.PacketRF.Shortening : PacketRF.Shortening := @PacketRF.shortening Join.WallTheory

theorem Join.PacketRF.Pricing : PacketRF.Pricing :=
  @PacketRF.pricing Join.SlotTheory Join.PacketRF.Shortening

theorem Join.C06.Transfer.Studio : C06.Transfer.Studio :=
  @C06.Transfer.studio C06.Transfer.sight
    (@C06.Transfer.casting Join.PacketRF.Transport Join.WallDetTheory)
    (@C06.Transfer.foundation Join.PacketRF.Transport)
    (@C06.Transfer.propagation Join.PacketRF.Transport Join.PacketRF.Pricing
       (@C06.Transfer.Grading.service Join.WallTheory Join.JetLaw))

theorem Join.C05.Iteration : @C05.Iteration Sheet.upTheory := @C05.iteration Sheet.upTheory

theorem Join.C05.Grid.SectionsTheory : C05.Grid.SectionsTheory :=
  @C05.Grid.sectionsTheory HMat.regionTheory

theorem Join.C05.Grid.VolumeTheory : C05.Grid.VolumeTheory :=
  @C05.Grid.volumeTheory HMat.regionTheory

theorem Join.C05.Couple.SplitTheory : C05.Couple.SplitTheory :=
  @C05.Couple.split_service HMat.regionTheory Join.C05.Grid.SectionsTheory
    Join.C05.Grid.VolumeTheory

theorem Join.C05.Couple.AtomAPI : C05.Couple.AtomAPI := @C05.Couple.atomAPI HMat.regionTheory

theorem Join.C05.Couple.FiniteWitness : C05.Couple.FiniteWitness :=
  @C05.Couple.finiteWitness Join.C05.Couple.SplitTheory HMat.regionTheory
    Join.C05.Couple.AtomAPI
    (@C05.Couple.ledger HMat.regionTheory Join.C05.Grid.SectionsTheory
       (@C05.scoreDetection Sheet.upTheory HMat.regionTheory Join.C05.Grid.SectionsTheory
          Join.C05.Grid.VolumeTheory))
    (@C05.Couple.shear HMat.regionTheory Join.C05.Couple.AtomAPI)
    (@C05.Couple.condition HMat.regionTheory Join.C05.Grid.SectionsTheory
       Join.C05.Grid.VolumeTheory)
    (@C05.Couple.flatness Join.C05.Couple.AtomAPI HMat.regionTheory Join.C05.Grid.SectionsTheory)

theorem Join.C05.VolumeCoupling : C05.VolumeCoupling :=
  @C05.Couple.finish
    (@C05.Couple.asymptote HMat.regionTheory Join.C05.Couple.SplitTheory Join.C05.Couple.AtomAPI
       (@C05.Couple.volumeDensity HMat.regionTheory Join.C05.Couple.AtomAPI)
       Join.C05.Couple.FiniteWitness)
    (@C05.Couple.collapse Join.C05.Couple.AtomAPI HMat.regionTheory Join.C05.Grid.SectionsTheory
       Join.C05.Grid.VolumeTheory)

theorem Join.C05.GridExtraction : @C05.GridExtraction Sheet.upTheory :=
  @C05.gridExtraction HMat.regionTheory Sheet.upTheory
    (@C05.Four.positiveScore Join.C05.Grid.SectionsTheory HMat.regionTheory)
    Join.C05.Grid.VolumeTheory Join.C05.Grid.SectionsTheory C05.GridLaw.cloud_service
    (@C05.GridLaw.deficit_service HMat.regionTheory)

theorem Join.FrameBridge.Zoom.{u} : FrameBridge.Zoom.{u} :=
  @FrameBridge.zoom.{u} Energy.gradedEI.{u}

theorem Join.FrameBridge.Extraction.{u} : FrameBridge.Extraction.{u} :=
  @FrameBridge.extraction.{u} FrameBridge.transport.{u} FrameBridge.attainment.{u}
    (@FrameBridge.gap.{u} Join.FrameBridge.Zoom.{u}) Energy.gradedEI.{u}
    Join.FrameBridge.Zoom.{u} FrameBridge.sharp.{u} Frames.frames.{u, (max 1 u), 0}

theorem Join.C05.Post.Variation : C05.Post.Variation := @C05.Post.variation HMat.regionTheory

theorem Join.C05.Post.Appending : C05.Post.Appending :=
  @C05.Post.appending Join.C05.Post.Variation HMat.regionTheory

theorem Join.C05.Post.Cultivation : C05.Post.Cultivation :=
  @C05.Post.Cult.cultivation HMat.regionTheory Join.C05.Post.Appending Join.C05.Post.Variation

theorem Join.C05.GridProduction : @C05.GridProduction Sheet.upTheory :=
  @C05.Realize.production Sheet.upTheory
    (@C05.Law.assemble.{0, 1} C05.Law.tools.{1}
       (@Orchard.swing.{0, 1} Orchard.dynamics.{0, 1} (@Orchard.retention.{0, 1} clearanceProof)
          Orchard.energyInput.{1} Energy.advancedEI.{1}) Join.FrameBridge.Extraction.{1})
    Join.C05.Post.Cultivation
    (@C05.Realize.develop Sheet.upTheory
       (@C05.Realize.exposure HMat.regionTheory Join.C05.Post.Variation Join.C05.Post.Appending)
       (@C05.Sat.saturation Sheet.upTheory)) (@C05.Realize.focusSpec HMat.regionTheory)

theorem Join.MRP.RecordEstimate : MRP.RecordEstimate := @MRP.recordEstimate MRP.projection.{0}
theorem Join.MRP.RecordSelection : MRP.RecordSelection := @MRP.recordSelection MRP.recordLaws

theorem Join.C05.InitialSeed : C05.InitialSeed :=
  @MRP.Initial.initialSeed (@MRP.Initial.plotting HMat.regionTheory) MRP.Initial.tapeTerms
    Join.C05.Post.Variation Join.C05.Post.Appending Join.C05.Post.Cultivation MRP.recordLaws
    Join.MRP.RecordEstimate Join.MRP.RecordSelection

theorem Join.C05.Coupling : @C05.Coupling Sheet.upTheory :=
  @C05.coupling Sheet.upTheory (@C05.collapseProof Sheet.upTheory Join.C05.Iteration)
    Join.C05.VolumeCoupling Join.C05.Iteration C05.worldTransport Join.C05.GridExtraction
    Join.C05.GridProduction Join.C05.InitialSeed
    (@C05.Generation.worldGeneration HMat.regionTheory Join.WallFreezeTheory)
    Permutations.permService (@C05.preparation Sheet.upTheory Join.C05.Iteration)
    Sep.transfer_proof

theorem Join.Coh.RFUITheory.{u} : Coh.RFUITheory.{u} :=
  @rfUITheory.{u} Join.SlotCompletion Join.Coh.KDTheory

theorem Join.C06.Transfer.MachineTheory : @C06.Transfer.MachineTheory Sheet.upTheory :=
  @C06.Transfer.machineTheory Sheet.upTheory Join.Coh.Limit.Theory.{0}
    Join.Coh.Limit.DiagTheory.{0} Join.Coh.ReturnTheory.{0} Coh.coordTheory
    (@rLimitTheory.{0} Join.RestrictionTheory Join.Coh.RFUITheory.{0}) Join.JetLaw
    Join.PacketRF.Transport Join.PacketRF.Pricing

theorem Join.C06.Transfer.Promotion : C06.Transfer.Promotion :=
  @C06.Transfer.promotion
    (@C06.Transfer.supplier
       (@C06.PP.tensor_theory Sheet.Abel.theory Builder.whiskering_available)
       Join.C06.Transfer.Studio C06.Transfer.use_press) Sheet.upTheory Join.C05.Coupling
    (@C06.Diagonal.first Sheet.upTheory Join.WallFreezeTheory) Join.C06.Transfer.MachineTheory

theorem Join.C06.Transfer.Service : C06.Transfer.Service :=
  @C06.Transfer.by_rounds Join.C06.Transfer.Promotion
    (@C06.Transfer.optimize Sheet.upTheory Join.C06.Transfer.MachineTheory
       (@C06.Transfer.seed Sheet.upTheory Join.PacketRF.Transport)
       (@C06.Transfer.cashCompact Sheet.upTheory) Join.PacketRF.Transport Join.PacketRF.Pricing)
    (@C06.Transfer.exit Sheet.upTheory Join.C06.Transfer.MachineTheory
       (@C06.Diagonal.second Sheet.upTheory Join.WallFreezeTheory) Join.PacketRF.Transport
       Join.PacketRF.Shortening)

theorem Join.Pen.Laws : Pen.Laws := @Pen.laws Pen.steps

theorem Join.PacketRF.VMarkSeed : PacketRF.VMarkSeed :=
  @PacketRF.vMarkSeed Join.Pen.Laws Join.WallDetTheory Join.PacketRF.Shortening

theorem Join.UnaryDeck : UnaryDeck :=
  @unaryDeck Join.UnaryShifts Join.UnaryCover Join.UnaryStable Join.Unary cubeLaw

theorem Join.FrameAPI : FrameAPI :=
  @Curve.proveFrameAPI Join.BandBasis Curve.Lattes.api Join.Curve.WidthRank cubeLaw
    Join.UnaryCover Join.UnaryDeck

theorem Join.HFrame.Kit : HFrame.Kit := @HFrame.kit Join.FrameAPI cubeLaw

theorem Join.Coh.HorizontalAPI : Coh.HorizontalAPI :=
  @HFrame.horizontalAPI Join.FrameAPI Join.HFrame.Kit Join.BandBasis Join.Curve.WidthRank

theorem Join.LitMult.Pencil : LitMult.Pencil := @LitKernel.pencil Join.Curve.WidthKernel

theorem Join.Tower.BaseMultAPI : Tower.BaseMultAPI :=
  @LitMult.baseMultAPI cubeLaw Join.Curve.WidthRank

theorem Join.Coh.MarkerAPI : Coh.MarkerAPI :=
  @HFrame.MarkerProof.markerAPI Join.Coh.HorizontalAPI Join.HFrame.Kit Join.FrameAPI
    Join.Curve.WidthRank cubeLaw Join.LitMult.Arithmetic Join.LitMult.Pencil
    Join.Tower.BaseMultAPI

theorem Join.VMark.JointTheory : VMark.JointTheory :=
  @VMark.jointTheory Join.Pen.Laws Join.Coh.MarkerAPI

theorem Join.LitMult.WallGeometry : LitMult.WallGeometry :=
  @LitKernel.wallGeometry cubeLaw Join.Curve.RR AG.Kernel.divLES Join.LitMult.Arithmetic
    Join.LitMult.Pencil

theorem Join.Coh.HWallsAPI : Coh.HWallsAPI :=
  @Coh.hwallsAPI Join.Coh.HorizontalAPI Join.LitMult.Arithmetic Join.LitMult.WallGeometry
    Join.WallDetTheory

theorem Join.Coh.HJetAPI : Coh.HJetAPI :=
  @Coh.hJetAPI Join.LitMult.Arithmetic Join.LitMult.WallGeometry Join.Tower.BaseMultAPI
    Join.Coh.MarkerAPI
    (@HFrame.axisImageAPI Join.FrameAPI Join.BandBasis Join.HFrame.Kit Join.Curve.WidthRank
       Join.LitMult.Arithmetic jetDivision Join.JetRowThm) Join.Coh.HWallsAPI Join.JetLaw

theorem Join.Coh.JetShortenAPI : Coh.JetShortenAPI :=
  @Coh.jetShortenAPI Join.LitMult.Arithmetic Join.JetLaw Join.Coh.MarkerAPI Join.Coh.HJetAPI
    Join.Coh.HWallsAPI

theorem Join.Cones.LoomTheory : Cones.LoomTheory :=
  @Cones.loomTheory Join.PacketRF.Pricing Join.Coh.HorizontalAPI Join.Coh.HJetAPI
    Join.Coh.JetShortenAPI
    (@Cones.Reed.provide Join.Coh.HJetAPI Join.Coh.HorizontalAPI Join.Coh.HWallsAPI
       Join.Coh.JetShortenAPI) Cones.threadTheory.{0}

theorem Join.VMark.PECTheory : VMark.PECTheory :=
  @VMark.Paint.theory Join.VMark.JointTheory Join.Coh.MarkerAPI Join.Cones.LoomTheory
    Join.Coh.HJetAPI Join.Coh.HWallsAPI Join.Tower.BaseMultAPI Join.LitMult.Arithmetic
    Join.Pen.Laws Cones.pairedThm.{0, 1}

theorem Join.VMark.TwoPair : VMark.TwoPair :=
  @SecondDiff.twoPair Pen.steps Join.Cones.LoomTheory Cones.pairedThm.{0, 1}
    Join.LitMult.Arithmetic Join.Tower.BaseMultAPI Join.Coh.MarkerAPI Join.Coh.HJetAPI
    Join.JetLaw Join.PacketRF.Pricing Join.VMark.JointTheory Join.VMark.PECTheory

theorem Join.Paired.StageTheory : Paired.StageTheory :=
  @Paired.Stage.proveTheory Join.VMark.JointTheory Join.VMark.PECTheory Join.VMark.TwoPair
    Join.Cones.LoomTheory Cones.pairedThm.{0, 1} Join.Coh.HorizontalAPI Join.Coh.HJetAPI
    Join.JetLaw Join.SlotTheory Join.PacketRF.Pricing Pen.steps
    (@Paired.proveClearTheory Sheet.upTheory Pen.steps Join.Coh.Limit.Theory.{0}
       Join.Coh.Limit.DiagTheory.{0} Join.Coh.ReturnTheory.{0})

theorem Join.Paired.AntiTheory : Paired.AntiTheory :=
  @Paired.proveAntiTheory Coh.Place.Evaluation.eval Pen.steps Join.Coh.MarkerAPI
    Join.Coh.HWallsAPI Join.Coh.HJetAPI Join.WallDetTheory Join.LitMult.Arithmetic
    Join.Tower.BaseMultAPI Cones.pairedThm.{0, 1} Join.VMark.PECTheory Join.VMark.JointTheory

theorem Join.Split.CompactTheory : Split.CompactTheory :=
  @Split.Round.compactTheory Sheet.upTheory Join.Coh.Limit.Theory.{0}
    Join.Coh.Limit.DiagTheory.{0} Join.Coh.ReturnTheory.{0}

theorem Join.Split.GenTheory : Split.GenTheory :=
  @Split.genTheory Split.backTheory Join.Split.CompactTheory
    (@Split.baseTheory Join.Split.CompactTheory Split.gameTheory)
    (@Split.keepTheory (@Split.viewTheory Split.gameTheory) Split.sightTheory)
    (@Split.retentionTheory Join.Coh.ComparisonTheory Join.Carpet.RealizationTheory
       Coh.prove_freshness)

theorem Join.SplittingTheory : SplittingTheory := @Split.splittingTheory Join.Split.GenTheory
theorem Join.Pen.WordService : Pen.WordService := @Pen.wordService Join.Pen.Laws

theorem Join.Ori.Orientation : Ori.Orientation :=
  @Ori.orientation
    (@Ori.alignTheory (@SF.Frame.theory Join.Pen.Laws) (@SF.Frame.joinTheory Join.Pen.Laws)
       (@SF.jointTheory Join.Pen.Laws) (@Ori.singleClosure Join.Pen.Laws) Join.Pen.Laws)
    (@Ori.synthesisTheory Join.Pen.Laws (@Ori.pdClosure Join.Pen.Laws) Join.Pen.WordService)

theorem Join.C06.Stage : C06.Stage :=
  @C06.stage Sheet.upTheory Join.Coh.NSatTheory
    (@C05.couplingInputTheory Join.UnaryCover Join.LitMult.Arithmetic Join.Curve.WidthKernel
       Join.Curve.WidthRank) Join.C06.Transfer.Service Join.PacketRF.VMarkSeed
    (@Paired.proveTheory Sheet.upTheory Join.Coh.NSatTheory (@Paired.proveLast Pen.steps)
       (@Paired.provePlay Pen.steps) Join.Paired.StageTheory Join.Paired.AntiTheory)
    Join.SplittingTheory Join.Ori.Orientation

theorem Join.Trials.Kit.FrameLaw : Trials.Kit.FrameLaw :=
  @Trials.Kit.frameLaw Join.VMark.JointTheory

theorem Join.Trials.Kit.FusionLaw : Trials.Kit.FusionLaw :=
  @Trials.Kit.fusionLaw Join.Trials.Kit.FrameLaw Join.Coh.MarkerAPI Join.Coh.HJetAPI
    Join.Cones.LoomTheory

theorem Join.Trials.Kit.DisplayLaw : Trials.Kit.DisplayLaw :=
  @Trials.Kit.displayLaw Join.Trials.Kit.FrameLaw Join.Coh.MarkerAPI Join.Pen.Laws
    Join.VMark.PECTheory Join.Trials.Kit.FusionLaw

theorem Join.PacketRF.RetrofitTheory : PacketRF.RetrofitTheory :=
  @PacketRF.RetrofitProof.provide Join.PacketRF.Pricing Join.PacketRF.Shortening

theorem Join.Cones.CostTheory : Cones.CostTheory :=
  @Cones.CostProof.provide Join.SlotTheory Switch.service.{0} Join.Coh.MarkerAPI
    Join.Coh.HJetAPI Join.PacketRF.RetrofitTheory Join.Cones.LoomTheory Cones.pairedThm.{0, 1}
    Coh.feeTheory Join.JetLaw

theorem Join.PhaseV.MaskTheory : PhaseV.MaskTheory :=
  @PhaseV.maskTheory Join.Pen.Laws Cones.pairedThm.{0, 1} Join.Coh.HJetAPI
    Join.Coh.HorizontalAPI Join.VMark.JointTheory Join.VMark.PECTheory

theorem Join.Trials.BatchService : Trials.BatchService :=
  @Trials.batchService (@Trials.motionLaw Join.Coh.HorizontalAPI Join.Cones.LoomTheory)
    Join.Trials.Kit.DisplayLaw
    (@Trials.Kit.ratesLaw Join.Trials.Kit.FrameLaw Join.Coh.MarkerAPI Join.Pen.Laws
       Join.VMark.PECTheory Join.Trials.Kit.FusionLaw Eul.gramTheory Join.VMark.TwoPair)
    (@Trials.Kit.naturalLaw Join.Trials.Kit.FrameLaw Join.Coh.MarkerAPI Join.Coh.HJetAPI
       Join.Cones.LoomTheory Join.Trials.Kit.DisplayLaw)
    (@Trials.Kit.priceLaw Join.Cones.CostTheory Join.PacketRF.RetrofitTheory Join.SlotTheory
       Join.Trials.Kit.FrameLaw Join.Trials.Kit.FusionLaw Join.Coh.MarkerAPI)
    (@Trials.Kit.signalLaw Join.Trials.Kit.FrameLaw Join.Coh.MarkerAPI Join.Pen.Laws
       Join.VMark.PECTheory Join.PhaseV.MaskTheory Eul.gramTheory)

theorem Join.PhaseV.CalibrationTheory : PhaseV.CalibrationTheory :=
  @PhaseV.provideCalibrationTheory Join.PhaseV.MaskTheory Join.Pen.Laws Eul.gramTheory

theorem Join.PhaseRF.BridgeTheory : PhaseRF.BridgeTheory :=
  @PhaseRF.bridgeTheory PhaseRF.localTheory

theorem Join.C07.RawThm : C07.RawThm :=
  @Trials.Rig.rawThm
    (@Trials.Rig.supplyThm Join.Trials.BatchService
       (@C06.Transfer.unfreeze Sheet.upTheory Join.C06.Transfer.MachineTheory
          Join.PacketRF.Transport) Join.PacketRF.VMarkSeed) Trials.Rig.builtThm
    (@Trials.Rig.readThm Trials.provideDecoder Join.WallDetTheory)
    (@Trials.Rig.calibrationThm Trials.provideDecoder Join.PhaseV.CalibrationTheory)
    (@Trials.Rig.loopThm Trials.provideDecoder PhaseRF.moveTheory PhaseRF.localTheory
       Join.PhaseRF.BridgeTheory)
    (@Trials.separation Join.PhaseRF.KernelTheory Join.SlotTheory Join.PhaseRF.PrSlotTheory)

theorem Join.EvalFlatTheory : @EvalFlatTheory Coh.Place.Evaluation.eval :=
  @Coh.Place.Evaluation.evalFlat Coh.Place.Evaluation.eval

theorem Join.VMark.VerticalTheory : VMark.VerticalTheory :=
  @VMark.verticalTheory Join.Coh.MarkerAPI Pen.steps Join.VMark.JointTheory Join.VMark.PECTheory

theorem Join.PhaseV.CrossingTheory : @PhaseV.CrossingTheory Coh.Place.Evaluation.eval :=
  @Braid.crossingTheory Coh.Place.Evaluation.eval
    (@Braid.HTriple.horizontalTheory Coh.Place.Evaluation.eval Join.Coh.MarkerAPI
       Join.Coh.HWallsAPI Join.Tower.BaseMultAPI Join.LitMult.Arithmetic Join.Pen.Laws
       Join.EvalFlatTheory Join.Coh.HJetAPI)
    (@Braid.benchTheory Coh.Place.Evaluation.eval Join.EvalFlatTheory Join.Pen.Laws)
    (@Braid.priceTheory Coh.Place.Evaluation.eval Join.Pen.Laws Join.Coh.MarkerAPI
       Join.Coh.HJetAPI Join.VMark.JointTheory Join.VMark.PECTheory Join.PhaseV.MaskTheory
       Join.PhaseV.CalibrationTheory Join.EvalFlatTheory)
    (@Braid.Setup.Pin.verticalTheory Coh.Place.Evaluation.eval Join.EvalFlatTheory
       Join.VMark.VerticalTheory Join.PhaseRF.BridgeTheory PhaseRF.localTheory)
    (@Braid.motor Coh.Place.Evaluation.eval Join.EvalFlatTheory Eul.gramTheory Join.Pen.Laws)
    (@PhaseRF.support_service Coh.Place.Evaluation.eval PhaseRF.localTheory)

theorem Join.PhaseV.OperationTheory : PhaseV.OperationTheory :=
  @PhaseV.Move.operation Join.Pen.Laws Join.PacketRF.Transport PhaseRF.moveTheory
    Join.VMark.JointTheory Join.VMark.PECTheory Join.PhaseV.MaskTheory Join.Coh.HJetAPI
    Join.Coh.MarkerAPI

theorem Join.PhaseV.RebaseTheory : PhaseV.RebaseTheory :=
  @PhaseV.RebaseTheory.built
    (@Rot.unaryTheory Sheet.upTheory Join.Pen.Laws Eul.gramTheory Join.Coh.NSatTheory
       Join.Coh.ReturnTheory.{0} Join.Coh.Limit.Theory.{0} Join.Coh.Limit.DiagTheory.{0})
    (@Rot.rfRotation Join.Pen.Laws Join.SlotTheory) Join.Pen.Laws Eul.gramTheory
    Join.PhaseV.MaskTheory
    (@PhaseV.Move.spectator Join.VMark.JointTheory Join.VMark.PECTheory Join.PhaseV.MaskTheory
       Join.Coh.HJetAPI) Join.VMark.JointTheory Join.Coh.MarkerAPI Join.VMark.VerticalTheory
    Join.PhaseV.OperationTheory

theorem Join.ST.CosetService : @ST.CosetService Coh.Place.Evaluation.eval :=
  @ST.Coset.provide Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.ST.CheapService
    PhaseRF.localTheory

theorem Join.PhaseRF.PushThm : @PhaseRF.PushThm Coh.Place.Evaluation.eval :=
  @PhaseRF.pushService Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory PhaseRF.moveTheory
    tensorPressureTheory

theorem Join.C07.Stage : @C07.Stage Coh.Place.Evaluation.eval :=
  @C07.stage Coh.Place.Evaluation.eval Join.C07.RawThm Join.PhaseV.CrossingTheory
    Join.PhaseV.RebaseTheory Join.ST.CosetService Join.ST.UpgradeService
    (@ST.finish Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.ST.CheapService
       Join.ST.CosetService)
    Join.PhaseRF.PushThm rfTransport Join.PhaseV.OperationTheory

private theorem haarTraces [EvalTheory] [Tower.Existence] [C04.Construction]
    [C06.Stage] [C07.Stage]
    [C08.PhasePriceTheory] [C08.PriceTheory] [PhaseRF.CollisionThm] :
    RankCircuits.HW.HaarTraces := by
  classical
  intro E
  obtain ⟨T, rfl, _, _, ⟨_⟩⟩ := Tower.exists_tower E

  -- One system for both colors.
  let s : Finset Curve := {T.E, Curve.aux}
  have mem (h : Color) : h.curve T.E ∈ s := by cases h <;> simp [s]
  obtain ⟨P, W, _, _, _, _, _, _, _, _, sep, packet⟩ :=
    C04.Construction.simultaneous s ⟨_, mem .E⟩
  obtain ⟨⟨Y, hY, tag⟩, K, hK, supply⟩ :=
    C06.Stage.build T W P sep (fun h => packet _ (mem h))

  -- Phases with common rotation.
  have primes := fun h => (packet _ (mem h)).1
  have input : C07.Input P Y K := ⟨primes, hY, tag, hK, supply⟩
  obtain ⟨G, R, _, haar, trc, ready, _⟩ := C07.Stage.build input
  have := ready.toPrefull.hasTapes
  have := Rotation.rotor_law haar
  exact ⟨_, G, ⟨R, _, _, PhaseRF.CollisionThm.collision ready,
    C09.scaling R.rotor.price ready.toPrefull.h_eq_price⟩, haar, trc⟩

public theorem Join.arithmetic : RankCircuits.Arithmetic :=
  EllipticRank.arithmetic (@haarTraces Coh.Place.Evaluation.eval
    (@Tower.Construction.existence cubeLaw Join.UnaryCover Join.Curve.WidthRank)
    Join.C04.Construction Join.C06.Stage Join.C07.Stage
    Join.C08.PhasePriceTheory Join.C08.PriceTheory
    (@PhaseRF.collisionThm Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
       Join.PhaseRF.PrSlotTheory PhaseRF.localTheory Join.SlotTheory))

theorem Join.Coh.Pan.Theory : Coh.Pan.Theory :=
  @Coh.Pan.theory Sheet.upTheory Join.Coh.Limit.Theory.{0} Join.Coh.Limit.DiagTheory.{0}
    Join.Coh.ReturnTheory.{0}

theorem Join.C09.Weaver.Service : C09.Weaver.Service :=
  @C09.Weaver.service
    (@C09.Masks.service Sheet.upTheory Join.Coh.Pan.Theory Join.Coh.NSatTheory
       Join.C08.CoreTheory Join.C08.SectionTheory algebraTheory Join.C08.RectangleTheory
       Join.C08.StarTheory.{0} Join.C09.SoftHard.Service.{0})
    (@C09.Weaver.Formula.baseService Join.C08.StarTheory.{0} Join.C08.PriceTheory
       Join.C08.CoreTheory Join.Coh.Pan.Theory)

theorem Join.C09.Spine : @C09.Spine Coh.Place.Evaluation.eval Sheet.upTheory :=
  @C09.stage Coh.Place.Evaluation.eval Sheet.upTheory Join.C08.PhasePriceTheory
    Join.C08.PriceTheory
    (@PhaseRF.collisionThm Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
       Join.PhaseRF.PrSlotTheory PhaseRF.localTheory Join.SlotTheory)
    rational_line @C09.Energy.numeric.{1} Join.C09.Weaver.Service
    (@C09.lawServiceProof Join.C08.CoreTheory Join.C08.PriceTheory Join.C08.RectangleTheory
       Join.C08.StarTheory.{0} tensorPressureTheory)
    (@C09.Sky.matrixServiceProof (@C09.Sky.finish C09.Sky.middleServiceProof))
    (@C10.Room.service (@C10.Room.leafService Join.C08.CoreTheory Join.C08.StarTheory.{0})
       (@C10.Calib.provide C10.Sweep.service))

theorem Join.C10.QueryService : C10.QueryService :=
  @C10.queryService (@C10.Kernel.service C10.Sweep.service) C10.PP.theory
    (@C10.Room.signalStep tensorPressureTheory) C10.Room.recoveryStep

theorem Join.Diag.Pack.Theory.{u} : Diag.Pack.Theory.{u} :=
  @Diag.Pack.theory.{u} Coh.chartTheory

theorem Join.Diag.OuterTheorem.{u} : Diag.OuterTheorem.{u} :=
  @Diag.outerTheorem.{u} Join.Diag.Pack.Theory.{u}

theorem Join.Coh.Limit.FlattenTheory.{u, v, w} : Coh.Limit.FlattenTheory.{u, v, w} :=
  @Coh.Limit.FlattenProof.flattenTheory.{u, v, w} Join.Coh.Limit.Theory.{w}

theorem Join.Diag.BareTheory.{u} : Diag.BareTheory.{u} :=
  @Diag.BareProof.bareTheory.{u} Coh.chartTheory Join.Diag.Pack.Theory.{u}
    (@Diag.provideSlide.{u} Join.Diag.Pack.Theory.{u} Coh.chartTheory)

theorem Join.C10.Inking : C10.Inking := @C10.inking Sheet.upTheory

theorem Join.Diag.FlatTheory.{u, v, w} : Diag.FlatTheory.{u, v, w} :=
  @Diag.flatTheory.{u, v, w} Join.Diag.Pack.Theory.{v} Join.Diag.Pack.Theory.{w}

theorem Join.C10.CloseBatches : C10.CloseBatches :=
  @C10.Close.closeBatches (@C10.hasPortfolios C10.Geo.Seed.hasTowers) Join.Coh.Limit.Theory.{1}
    Join.Coh.Limit.FlattenTheory.{1, 0, 1} Join.Diag.Pack.Theory.{0} Join.Diag.Pack.Theory.{1}
    Join.Diag.FlatTheory.{1, 0, 1} C10.harnessTheory Join.C10.Inking
    (@C10.platen C10.Spectator.service)

theorem Join.C10.SlotTheory : C10.SlotTheory :=
  @C10.slotTheory Join.Coh.Limit.Theory.{0} Join.Diag.OuterTheorem.{0}
    (@C10.makeLens Join.C10.QueryService Join.Coh.Limit.FlattenTheory.{0, 0, 0}
       Join.Diag.BareTheory.{0})
    (@C10.makeBatch Join.Diag.BareTheory.{0} Join.C10.Inking C10.hasCollages Coh.chartTheory
       tensorPressureTheory) Join.C10.CloseBatches

theorem Join.Variation.Variational.{u} : Variation.Variational.{u} :=
  @Variation.variational.{u} (@Variation.knotTheorem.{u} @Variation.finiteBalance.{u})
    Energy.advancedEI.{u}

theorem Join.C10.Spine : @C10.Spine Sheet.upTheory :=
  @C10.spine Sheet.upTheory Join.C10.QueryService (@C10.firstVarService C10.Wing.rotorService)
    C10.returnService (@C10.wingLiftService C10.Wing.rotorService)
    (@C10.recoveryService C10.freezeService) C10.endpointService
    (@C10.varService C10.returnService C10.endpointService) C10.Isle.provideSites
    Join.C10.SlotTheory
    (@C10.gatewayService C10.Transfer.intervalTheorems Join.Diag.BareTheory.{1} Coh.chartTheory)
    (@C10.assembly
       (@Variation.matcher (@Variation.auditBound @Join.Variation.Variational.{1})
          @Variation.calc_service (@Variation.amplification @Join.Variation.Variational.{1})))
    (@C11.StageA.goodStep C11.WordGrid.install_service
       (@C11.Choose.selection MRP.recordLaws Join.MRP.RecordEstimate Join.MRP.RecordSelection))
    HasPerm.mapService (@C11.GridRich.gridRich_service.{0} Sheet.upTheory)

theorem Join.C11EC.CodeFacts : C11EC.CodeFacts :=
  @C11EC.provide_codeFacts AG.cohigher Curve.thetaPositive Join.Curve.RR cubeLaw Join.UnaryRR
    Join.Unary jetDivision Join.UnaryDeck

theorem Join.C11.SurfaceTheorem : C11.SurfaceTheorem :=
  @C11.surfaceTheorem Join.C11EC.CodeFacts C11.clamp

theorem Join.C11.DeltaQuad : C11.DeltaQuad :=
  @C11.Grid.provide_deltaQuad Join.C11.SurfaceTheorem

theorem Join.C11.SectionBasic : C11.SectionBasic :=
  @C11.sectionBasic Join.C11EC.CodeFacts Join.C11.DeltaQuad

theorem Join.C11.JointEI : C11.JointEI :=
  @C11.jointEI_proof Deg.compareGrade.{1} Join.C11.SectionBasic
    (@C11.Grid.provide_sectionEI Join.C11.SurfaceTheorem Join.C11.DeltaQuad
       Join.C11.SectionBasic)
    (@C11.Grid.provide_sectionEval Join.C11.SurfaceTheorem Join.C11.DeltaQuad
       Join.C11.SectionBasic)

theorem Join.C11.CAL.Planes : C11.CAL.Planes :=
  @C11.CAL.planes Join.C11.SectionBasic
    (@C11.CAL.supply Join.C11.SectionBasic
       (@C11.CAL.Pencil.select Join.C11.SectionBasic
          (@C11.sectionPencil Join.C11EC.CodeFacts Join.C11.DeltaQuad)) clearanceProof
       Join.C11.JointEI) Join.FrameBridge.Extraction.{1}

theorem Join.C11.DeltaCalls : C11.DeltaCalls :=
  @C11.Grid.provide_deltaCalls Join.C11.SurfaceTheorem Join.C11.DeltaQuad Join.C11.SectionBasic

theorem Join.C11EC.PathFacts : C11EC.PathFacts :=
  @C11EC.provide_pathFacts AG.cohigher Curve.thetaPositive Join.Curve.RR cubeLaw Join.UnaryRR
    Join.Unary jetDivision

theorem Join.C11.Projection.Service : C11.Projection.Service :=
  @C11.Projection.initialGauge Join.C11EC.CodeFacts Join.C11EC.PathFacts
    (@C11EC.coverFacts cubeLaw Join.Unary Join.UnaryDeck Join.C11EC.PathFacts)
    (@C11.sectionInterval C11.clamp Join.C11EC.CodeFacts Join.C11.DeltaQuad Join.C11.DeltaCalls)

theorem Join.C11.AtoB : C11.AtoB :=
  @C11.CAL.calibrated Join.C11.CAL.Planes
    (@C11.CAL.products Join.C11.SectionBasic
       (@C11.sectionProduct Join.C11EC.CodeFacts Join.C11.DeltaQuad Join.C11.DeltaCalls
          C11.clamp (@C11.prefixCell C11.clamp))) C11.CAL.Market.closing
    (@C11.CAL.launch Join.C11.SectionBasic Join.C11.Projection.Service) Join.C11.SectionBasic

theorem Join.C11.Build.SequenceTask : C11.Build.SequenceTask :=
  @C11.Build.sequence C11.powerService (@C11.powerGradeService Chart.freeTheory)
    Energy.gradedEI.{1} Sheet.upTheory
    (@C11.powerRealProvider.{1} Sheet.upTheory Join.Diag.BareTheory.{1}
       (@Deg.provideCompareSheet Deg.compareGrade.{1}) Coh.chartTheory)
    (@Realize.splitService.{1} Diag.Padding.padTheory.{1} Join.Diag.BareTheory.{1})

theorem Join.C11.Build.HorizontalTask : C11.Build.HorizontalTask :=
  @C11.Build.horizontal (@Deg.compareLimit_service Deg.provideCompareCalls.{1})
    Join.Diag.Pack.Theory.{1} Join.Diag.FlatTheory.{0, 1, 1}
    (@Realize.Pad.padLimitService.{0, 1} Join.Diag.Pack.Theory.{1}
       Join.Diag.FlatTheory.{0, 1, 1})

theorem Join.Label.ColumnShift.API : Label.ColumnShift.API :=
  @Label.ColumnShift.proof Chart.freeTheory

theorem Join.C11.GaugeOp.SecService : C11.GaugeOp.SecService :=
  @C11.GaugeOp.secService Join.C11EC.PathFacts

theorem Join.C11.GrAssign.BinaryService : C11.GrAssign.BinaryService :=
  @C11.GrAssign.binaryService Join.C11.GaugeOp.SecService Join.C11EC.CodeFacts
    Join.C11EC.PathFacts

theorem Join.C11EC.AmpleFacts : C11EC.AmpleFacts :=
  @C11EC.provide_ampleFacts AG.cohigher Curve.thetaPositive

theorem Join.C11.OpStepTheorem : C11.OpStepTheorem :=
  @C11.opStepTheorem (@C11.assign_theorem C11.powerService C11.CoupledPlane.api)
    C11.CoupledPlane.api Join.Label.ColumnShift.API
    (@C11.XY.unaryService Join.C11.GaugeOp.SecService Join.C11.GrAssign.BinaryService
       Join.C11EC.CodeFacts Join.C11EC.PathFacts cubeLaw C11.Op.minimalService)
    Join.C11.GrAssign.BinaryService Join.C11.GaugeOp.SecService Chart.freeTheory
    (@C11.Op.liftService Join.C11EC.AmpleFacts)
    (@C11.XY.readingService Join.C11EC.PathFacts cubeLaw Join.C11EC.CodeFacts)
    Join.C11EC.PathFacts Join.C11EC.AmpleFacts

theorem Join.C11.HiddenEI : C11.HiddenEI := @C11.HiddenEI.supply Energy.gradedEI.{1}

theorem Join.C11.Spectrum.StrongTheory : C11.Spectrum.StrongTheory :=
  @C11.Spectrum.strongTheory Join.C11.HiddenEI Chart.freeTheory

theorem Join.C11.Spectrum.MassTheorem : C11.Spectrum.MassTheorem :=
  @C11.Spectrum.massTheorem Join.C11EC.AmpleFacts cubeLaw

theorem Join.C11.Spectrum.PureTheorem : C11.Spectrum.PureTheorem :=
  @C11.Spectrum.pureTheorem Join.C11.Spectrum.StrongTheory Join.Label.ColumnShift.API
    Join.C11.Spectrum.MassTheorem
    (@C11.Spectrum.singleTheorem Join.C11EC.AmpleFacts Join.C11.Spectrum.MassTheorem
       C11.Spectrum.transparency) Join.C11.HiddenEI C11.Spectrum.Split.solution

theorem Join.C11.Moment.PassageTheorem : C11.Moment.PassageTheorem :=
  @C11.Moment.passageTheorem Chart.freeTheory Label.Scored.apiService Label.Scored.chartService
    Join.Label.ColumnShift.API
    (@C11EC.provide_incidenceFacts Curve.thetaPositive AG.cohigher Join.Curve.RR Join.UnaryRR
       cubeLaw Join.C11EC.PathFacts Join.C11EC.CodeFacts)
    (@C11.Moment.evaluator Join.C11EC.PathFacts Chart.freeTheory)

theorem Join.C11.CostBound : C11.CostBound :=
  @C11.Cost.bound Label.Scored.apiService Label.Scored.energyService

theorem Join.C11.MomentTheorem : C11.MomentTheorem :=
  @C11.Moment.momentTheorem C11.Moment.probe_theorem C11.Moment.Chamber.chamber_service
    Join.C11.Moment.PassageTheorem
    (@C11.Moment.corridorProvider
       (@C11.Moment.Trial.assayService Label.Scored.apiService Join.C11.CostBound)
       Chart.freeTheory Label.Scored.chartService Energy.gradedEI.{1} Deg.matrixLimitService.{0})

theorem Join.C11.DToE : C11.DToE :=
  @C11.Album.fromDToE
    (@C11.Album.cylinderTheorem Label.Scored.apiService Label.Scored.chartService
       Chart.freeTheory)
    (@C11.Gram.proveThin Join.C11EC.CodeFacts cubeLaw Join.C11.HiddenEI Join.C11.CostBound
       Label.Scored.apiService Label.Scored.chartService Join.C11.Spectrum.StrongTheory)
    Chart.freeTheory Label.Scored.apiService

theorem Join.C11.CToE : C11.CToE :=
  @C11.cToE
    (@C11.Spectrum.spectrum_service Join.C11.Spectrum.PureTheorem cubeLaw Join.C11EC.AmpleFacts
       Chart.freeTheory Join.Label.ColumnShift.API Label.Scored.apiService
       Label.Scored.chartService Label.Sandwich.sandwichService) Join.C11.MomentTheorem
    Join.C11.DToE

theorem Join.C11.Stage : C11.Stage :=
  @C11.stage
    (@C11.installer Join.Coh.Limit.Theory.{0} Join.Coh.Limit.FlattenTheory.{0, 1, 1}
       Join.Diag.FlatTheory.{0, 1, 1})
    (@C11.guardService.{1} Join.Diag.Pack.Theory.{1} Deg.compareGrade.{1}) Join.C11.AtoB
    (@C11.Build.bToC Join.C11.Build.SequenceTask
       (@C11.Plane.verticalTask Deg.matrixLimitService.{0}) Join.C11.Build.HorizontalTask
       C11.Build.sealTask) C11.gradeStep_service Join.C11.OpStepTheorem Join.C11.CToE
    (@C11.Ferry.paletteProvider Join.Diag.BareTheory.{1} Coh.chartTheory Chart.freeTheory
       tensorPressureTheory)
    (@C11.Ferry.bridge Coh.chartTheory
       (@C11.Ferry.land Coh.chartTheory Join.Diag.BareTheory.{1}))

theorem Join.Pen.FamilyService : Pen.FamilyService := @Pen.familyService Join.Pen.Laws

theorem Join.C12.Calibration : C12.Calibration :=
  @C12.calibration
    (@C12.CalBase.refineThm Join.Diag.Pack.Theory.{1} tensorPressureTheory
       Join.Diag.OuterTheorem.{1}) C12.CalBase.condition.{1}
    (@C12.CalBase.calibrate.{1} (@C12.CalBase.gauges.{1} cubeLaw)
       (@C12.CalBase.rigidity.{1} cubeLaw))
    (@C12.CalBase.padding Join.Diag.BareTheory.{1} Coh.chartTheory)
    C12.CalBase.specialization.{1, 1, 1}
    (@C12.CalBase.evaluation cubeLaw Join.Pen.Laws Join.Pen.FamilyService)
    (@C12.CalBase.bake Join.Diag.FlatTheory.{1, 1, 1})

theorem Join.Renew.HatTheory : Renew.HatTheory :=
  @Renew.hatTheory Coh.Place.Evaluation.eval Join.ST.UpgradeService Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory Join.PhaseRF.InputThm Join.C08.CoreTheory Join.C08.SectionTheory
    Join.C08.PhasePriceTheory
    (@C08.sectionDiagTheory tensorPressureTheory Join.C08.CoreTheory Join.C08.SectionTheory
       Join.C08.PriceTheory algebraTheory) tensorPressureTheory
    (@Renew.StableProof.stableRankTheory Join.PhaseRF.KernelTheory PhaseRF.localTheory)

theorem Join.Renew.AbilityTheory.{u} : Renew.AbilityTheory.{u} :=
  @Renew.abilityTheory.{u} Join.Renew.HatTheory Join.C08.CoreTheory Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory
    (@Renew.rawTheory.{u} Coh.Place.Evaluation.eval Join.C08.PhasePriceTheory
       Join.PhaseRF.InputThm Join.PhaseRF.KernelTheory Join.PhaseRF.PrSlotTheory
       Join.C08.SectionTheory Join.Renew.HatTheory) Join.Coh.RFUITheory.{u}
    (@Renew.buildMatchTheory.{u} Join.Coh.RFUITheory.{u}) Coh.Place.Evaluation.eval
    (@Renew.gearTheory Join.PhaseRF.KernelTheory Join.PhaseRF.PrSlotTheory
       Coh.Place.Evaluation.eval Join.C08.PhasePriceTheory Join.PhaseRF.PushThm
       Join.ST.UpgradeService)

theorem Join.Renew.ExtensionTheory.{u} : Renew.ExtensionTheory.{u} :=
  @Renew.extensionTheory.{u} Join.Pen.FamilyService
    (@Renew.seatTheory.{u} Join.Diag.Pack.Theory.{u})
    (@Renew.mixedTheory.{u} Join.Pen.FamilyService Join.Diag.Pack.Theory.{u})
    (@Renew.liftTheory.{u} Join.Diag.BareTheory.{u}
       (@Diag.provideRight.{u} Join.Diag.Pack.Theory.{u}))
    (@Renew.providePrep.{u} Join.Diag.BareTheory.{u} Join.Pen.FamilyService Join.Pen.Laws
       Diag.Padding.padTheory.{u}) Join.Renew.AbilityTheory.{u}

theorem Join.C12.Stage : C12.Stage :=
  @C12.stage Join.C12.Calibration Join.Diag.Pack.Theory.{1}
    (@Diag.bakeTheory Join.Diag.BareTheory.{1} Coh.chartTheory Join.Pen.Laws)
    (@C12.Axes.synthesis
       (@C12.Desk.theorem_diagonal Join.Pen.Laws Join.Pen.FamilyService Eul.gramTheory)
       Join.Pen.Laws Join.Pen.FamilyService) Join.Renew.ExtensionTheory.{1}

theorem Join.C13.Match.Service : C13.Match.Service := @C13.Match.comparison Pen.steps

theorem Join.C13.OpenBank : C13.OpenBank :=
  @C13.Opening.openBank provideSlotAffine Join.SlotTheory Join.Pen.Laws rfTransport
    Join.PacketRF.Transport Join.PacketRF.Pricing Join.PacketRF.RetrofitTheory
    Join.VMark.VerticalTheory (@C13.Center.provide Pen.steps) Join.C13.Match.Service

theorem Join.Sheet.BackAPI : Sheet.BackAPI := @Sheet.BackAPI.proved Builder.mirrorExists

theorem Join.Mix.PacketAPI : Mix.PacketAPI :=
  @Mix.packetAPI Join.LitMult.Arithmetic Join.Sheet.BackAPI

theorem Join.Mix.MarkerAPI : Mix.MarkerAPI :=
  @Mix.markerAPI Join.Coh.HJetAPI Join.Coh.HorizontalAPI Join.Mix.PacketAPI
    Join.LitMult.Arithmetic

theorem Join.Mix.DisplaceAPI : Mix.DisplaceAPI :=
  @Mix.displaceAPI Join.C13.Match.Service Join.Mix.PacketAPI Join.Sheet.BackAPI

theorem Join.PhaseV.ProfileTheory : PhaseV.ProfileTheory :=
  @PhaseV.profileTheory Join.Pen.Laws Eul.gramTheory Join.VMark.JointTheory Join.VMark.PECTheory
    Join.PhaseV.MaskTheory Join.PhaseRF.KernelTheory

theorem Join.C13.Calibration.Dawn.FormTheory : C13.Calibration.Dawn.FormTheory :=
  @C13.Calibration.Dawn.formTheory Join.PhaseV.ProfileTheory Join.VMark.JointTheory
    Join.VMark.PECTheory

theorem Join.C13.Calibration.Dawn.DawnTheory : C13.Calibration.Dawn.DawnTheory :=
  @C13.Calibration.Dawn.dawnTheory Join.PhaseV.ProfileTheory
    Join.C13.Calibration.Dawn.FormTheory
    (@C13.Calibration.Dawn.comparisonTheory Join.VMark.JointTheory Join.Coh.MarkerAPI
       Join.Coh.HJetAPI Join.Pen.Laws Join.C13.Calibration.Dawn.FormTheory
       Join.PhaseV.ProfileTheory) (@C13.Calibration.pixelService Join.Pen.Laws Eul.gramTheory)

theorem Join.C13.Conservation.RuleService : C13.Conservation.RuleService :=
  @C13.Conservation.ruleService Pen.steps

theorem Join.C13.Conservation.ExpansionService : C13.Conservation.ExpansionService :=
  @C13.Conservation.expansionService Join.C13.Conservation.RuleService

theorem Join.C13.Conservation.EnergyService : C13.Conservation.EnergyService :=
  @C13.Conservation.energyService Join.C13.Conservation.RuleService

theorem Join.C13.Conservation.TensorService : C13.Conservation.TensorService :=
  @C13.Conservation.tensorService Pen.steps Join.C13.Conservation.RuleService

theorem Join.C13.Cube.Grade : C13.Cube.Grade :=
  @C13.Cube.Grading.grade Coh.Place.Evaluation.eval
    (@C13.Calibration.transferService Join.Pen.Laws Eul.gramTheory)
    (@C13.Cube.Grading.tilingTheory Coh.Place.Evaluation.eval Join.C08.PriceTheory
       Join.C08.PhasePriceTheory Join.PhaseRF.KernelTheory Join.PhaseRF.PushThm)
    (@C13.Cube.Grading.seedTheory Coh.Place.Evaluation.eval Join.VMark.JointTheory
       Join.PhaseV.ProfileTheory Join.Pen.Laws Join.C13.Calibration.Dawn.DawnTheory)
    (@C13.Cube.Grading.sproutTheory Coh.Place.Evaluation.eval Join.PhaseRF.PushThm
       Join.PhaseRF.PrSlotTheory Join.Pen.FamilyService Join.Pen.Laws Join.PhaseRF.KernelTheory)
    (@C13.Conservation.singleService Join.C13.Conservation.RuleService
       Join.C13.Conservation.ExpansionService Join.C13.Conservation.EnergyService
       Join.C13.Conservation.TensorService)
    (@C13.Conservation.pairingService Join.Pen.Laws Eul.gramTheory
       Join.C13.Conservation.RuleService Join.C13.Conservation.ExpansionService
       Join.C13.Conservation.EnergyService)
    (@C13.Conservation.jointService Join.C13.Conservation.EnergyService
       Join.C13.Conservation.ExpansionService Join.C13.Conservation.RuleService
       Join.C13.Conservation.TensorService)

theorem Join.C13.Trial.Shipping : C13.Trial.Shipping :=
  @C13.Trial.shipping (@C13.Cube.DeckBuild.deal Join.Pen.Laws Join.VMark.JointTheory)
    Join.C13.Cube.Grade rfTransport
    (@C13.Trial.boxing Join.VMark.PECTheory Join.Cones.LoomTheory Join.Mix.MarkerAPI
       Join.Pen.Laws)
    (@C13.Trial.receiving Join.Pen.Laws Join.Mix.MarkerAPI Join.Mix.PacketAPI
       Join.C13.Match.Service Join.Cones.LoomTheory)

theorem Join.C13.AxisFinish : C13.AxisFinish :=
  @C13.Trial.finish Join.C13.OpenBank
    (@C13.Trial.geometry Join.Cones.LoomTheory Join.Mix.MarkerAPI Join.Mix.PacketAPI
       Join.Mix.DisplaceAPI) Join.C13.Trial.Shipping
    (@C13.Trial.numeric Join.Cones.CostTheory (@C13.Amp.provide Pen.steps) Join.Mix.MarkerAPI)

theorem Join.C13.Translate : C13.Translate :=
  @C13.translate Join.C13.AxisFinish Coh.Place.Evaluation.eval
    (@C13.Vertical.serviceProof rfTransport Join.Pen.Laws Join.PhaseRF.KernelTheory
       Join.PhaseRF.PrSlotTheory) Join.PhaseRF.PushThm rfTransport Join.PhaseV.OperationTheory

theorem Join.C13.Stage : C13.Stage :=
  @C13.stage Mix.seedService
    (@Mix.construction Join.Coh.MarkerAPI Join.Tower.BaseMultAPI Join.Pen.Laws
       Join.Pen.WordService) Join.Coh.HorizontalAPI (@Mix.EnergySlope.energyService Pen.steps)
    (@Mix.transferAPI Join.C13.Match.Service Join.LitMult.Arithmetic Join.Coh.HorizontalAPI
       Join.Coh.HWallsAPI) Join.C13.Translate

theorem Join.Coh.Book.EncAPI : Coh.Book.EncAPI :=
  @Coh.Book.encAPI Join.Sheet.BackAPI HeckeWeil.AR.strikeAPI

theorem Join.Coh.BackLocal : Coh.BackLocal := @Coh.BackLocal.proved Join.Sheet.BackAPI

theorem Join.C14.DrumAPI : C14.DrumAPI :=
  @C14.drumAPI Join.Sheet.BackAPI Join.Coh.BackLocal Join.SlotTheory

theorem Join.C14.Duo.API : C14.Duo.API := @C14.Duo.api Join.Sheet.BackAPI Join.C14.DrumAPI

theorem Join.C14.PacketAPI : C14.PacketAPI :=
  @C14.Packets.providePacketAPI Join.Sheet.BackAPI Join.C14.DrumAPI Join.Coh.BackLocal

theorem Join.Coh.Affordable.API : Coh.Affordable.API :=
  @Coh.Folding.affordableAPI Join.Sheet.BackAPI

theorem Join.C14.StageExit : C14.StageExit :=
  @C14.Stage.assembly Join.C14.Duo.API
    (@C14.Duo.paired Join.Sheet.BackAPI Cones.pairedThm.{0, 1}) Join.Sheet.BackAPI
    Join.C14.PacketAPI
    (@C14.Terrain.shale Join.Sheet.BackAPI Join.C14.DrumAPI Join.Coh.BackLocal)
    (@C14.Terrain.climb Join.Sheet.BackAPI Join.C14.DrumAPI Join.C14.Duo.API)
    (@C14.Stage.Shelf.supply Join.Sheet.BackAPI Join.Mix.PacketAPI Join.Mix.MarkerAPI
       Join.Mix.DisplaceAPI Join.JetLaw Join.Coh.BackLocal Join.Coh.Affordable.API
       Join.Coh.JetShortenAPI) Join.Coh.Book.EncAPI Join.Coh.Affordable.API
    (@JetProof.provideBeacon Join.Sheet.BackAPI Join.Coh.Affordable.API Join.JetLaw
       Join.JetRowThm
       (@Peak.peaks cubeLaw Join.UnaryStable Join.UnaryCover Join.BandBasis Curve.Lattes.api))
    (@C14.Beacon.lit Join.Sheet.BackAPI Join.Coh.Affordable.API
       (@Coh.Folding.arch Join.Sheet.BackAPI Join.Coh.BackLocal))
    (@C14.Beacon.flame Join.Sheet.BackAPI Join.Coh.Book.EncAPI
       (@C14.Beacon.seeds Join.Sheet.BackAPI Join.Coh.Book.EncAPI)
       (@C14.stabilize Join.Sheet.BackAPI Join.Coh.Book.EncAPI))

theorem Join.C14.RidgePack : C14.RidgePack :=
  @C14.Ridge.Wind.ridgePack Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI

theorem Join.C14.Reception : C14.Reception :=
  @C14.Drum.reception Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI

theorem Join.C14.FiniteSurvival : C14.FiniteSurvival :=
  @C14.finiteSurvival Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI

theorem Join.C14.Drum.TapeComparison : C14.Drum.TapeComparison :=
  @C14.Drum.tapeComparison Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI
    Join.C14.Reception Join.C14.FiniteSurvival C14.Reel.entropy

theorem Join.C14.OneTag : C14.OneTag :=
  @C14.oneTag Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI Join.C14.RidgePack
    Join.C14.Reception Join.C14.FiniteSurvival C14.Reel.entropy Join.C14.Drum.TapeComparison
    (@C14.Drum.Lifting.liftBound Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI
       Join.C14.Reception Join.C14.FiniteSurvival C14.Reel.entropy)

theorem Join.C14.Detect.EchoTheory : C14.Detect.EchoTheory :=
  @C14.Detect.echoTheory Join.Sheet.BackAPI Join.Coh.BackLocal

theorem Join.C14.Detect.Kernel : C14.Detect.Kernel :=
  @LitKernel.Detect.kernel Join.LitMult.Arithmetic cubeLaw Join.Curve.RR AG.Kernel.divLES

theorem Join.C14.Detect.Resonance : C14.Detect.Resonance :=
  @C14.Detect.resonance Join.C14.Detect.Kernel Join.LitMult.Arithmetic Join.Mix.PacketAPI
    (@Mix.shearAPI Join.Coh.MarkerAPI Join.LitMult.Arithmetic Join.Pen.Laws Join.Sheet.BackAPI)
    Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.Detect.EchoTheory

theorem Join.Mix.ReturnsThm : Mix.ReturnsThm :=
  @C14.Detect.conclusion Join.Sheet.BackAPI Join.Coh.Book.EncAPI Join.C14.StageExit
    (@C14.Ridge.Wind.simultaneous Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI
       Join.C14.OneTag Join.C14.Drum.TapeComparison Join.C14.RidgePack)
    (@C14.collision
       (@C14.shelf_collision Join.Sheet.BackAPI Join.Coh.BackLocal
          (@C14.Crash.Arena.impact.{1} ShaFiniteness.Thermal.packing.{1})) Join.Sheet.BackAPI
       Join.Coh.BackLocal Join.Coh.Book.EncAPI)
    (@C14.Detect.readout Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.Detect.EchoTheory)
    (@C14.Detect.interference Join.Sheet.BackAPI Join.Mix.PacketAPI Join.LitMult.Arithmetic
       Join.C14.Detect.Kernel Join.Coh.HWallsAPI Join.WallDetTheory Join.Mix.MarkerAPI
       Join.Coh.JetShortenAPI) Join.C14.Detect.Resonance

theorem Join.Mix.AlignAPI : Mix.AlignAPI :=
  @alignAPI Join.Sheet.BackAPI Join.LitMult.Arithmetic
    (@LitKernel.singleWall Join.Curve.RR AG.Kernel.divLES Join.LitMult.Arithmetic)
    Join.LitMult.Pencil

theorem Join.Mix.ComparisonThm : Mix.ComparisonThm :=
  @Compare.providesComparison Join.Sheet.BackAPI
    (@Compare.BeamAux.beamService Join.Sheet.BackAPI Join.C14.Duo.API Cones.pairedThm.{0, 1})
    Join.Coh.BackLocal Join.C14.DrumAPI Join.C14.PacketAPI
    (@C14.Drum.oneTest Join.Sheet.BackAPI Join.Coh.BackLocal Join.C14.DrumAPI Join.C14.Reception
       Join.C14.FiniteSurvival C14.Reel.entropy)
    (@Compare.provideHorizontal Join.Sheet.BackAPI Join.Coh.BackLocal Join.Mix.AlignAPI
       Join.LitMult.Arithmetic)

theorem Join.C15.Endpoint.Splitting : C15.Endpoint.Splitting :=
  @C15.Endpoint.splitting
    (@C15.Endpoint.Axis.axisPatch Join.LitMult.Arithmetic Join.Tower.BaseMultAPI)
    (@LitKernel.Endpoint.rectangle Join.Curve.RR AG.Kernel.divLES cubeLaw Join.Unary jetDivision)
    cubeLaw Join.LitMult.Arithmetic

theorem Join.C15.Stage : C15.Stage :=
  @C15.stage (@Mix.Restoration.restoration Pen.steps Join.Sheet.BackAPI) Join.Mix.ReturnsThm
    (@Mix.propagationThm Join.Sheet.BackAPI Coh.prove_flagLattice Join.Mix.PacketAPI
       Join.Mix.AlignAPI Join.LitMult.Arithmetic Join.LitMult.WallGeometry)
    Join.Mix.ComparisonThm
    (@Mix.provideSupport Join.LitMult.Arithmetic Join.Sheet.BackAPI Join.Coh.BackLocal
       Join.Mix.AlignAPI)
    (@C15.Endpoint.independence Join.Sheet.BackAPI Join.LitMult.Arithmetic
       Join.C15.Endpoint.Splitting (@C15.Endpoint.descent Join.Tower.BaseMultAPI))

theorem Join.Split.Theory.{u} : @Split.Theory.{u} Sheet.upTheory :=
  @Split.theory.{u} Sheet.upTheory
    (@Split.upgradeTask Sheet.upTheory C08.Approx.Polarize.split C08.Approx.comm)
    (@Split.installTask.{u} Sheet.upTheory
       (@Split.liftTask.{u} Sheet.upTheory Split.Fitting.build)
       (@Split.readTask Split.Fitting.build) Split.venue_provider)
    (@Split.executeTask.{u} Sheet.upTheory (@Split.correctTask Split.venue_provider)
       Split.venue_provider) (@Split.amplifyTask.{u} Sheet.upTheory Split.venue_provider)
    Split.reduceTask

public theorem Join.LowerShort : LowerShort :=
  @Spine.lowerShort Sheet.upTheory Coh.Place.Evaluation.eval
    (@Tower.Construction.existence cubeLaw Join.UnaryCover Join.Curve.WidthRank)
    Join.C04.Construction Join.C06.Stage Join.C07.Stage
    Join.C09.Spine Join.C10.Spine Join.C11.Stage
    (@C12.installer Join.Coh.Limit.Theory.{1} Join.Coh.Limit.DiagTheory.{1}
       Join.Coh.Limit.FlattenTheory.{1, 1, 1} Coh.coordTheory) Join.C12.Stage Join.C13.Stage
    Join.C15.Stage Permutations.permService Join.RestrictionTheory Coh.coordTheory
    Join.Coh.Limit.Theory.{0} Join.Coh.Limit.DiagTheory.{0} Join.PhaseRF.PushThm BookData.keep
    Coh.IsoSatProof.serviceProof.{1}
    (@Split.spine.{1} Sheet.upTheory Join.Split.Theory.{1} Join.SplittingTheory
       Join.Coh.NSatTheory) Join.C08.OptimizerTheory (@padTheory Join.C08.CoreTheory)
    (@C08.persistence Join.C08.CoreTheory) Join.C08.PhasePriceTheory

end OAI.NumberTheory.BSD.RADCOM
